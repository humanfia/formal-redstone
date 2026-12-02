"""Score observations from the vanilla recorder. No redstone physics is simulated here."""

from collections import Counter
import math

from model import AIR, DIRECTIONS, PISTONS, QUARTZ, SLIPPERY, STONE, Box, add, block_id, properties
from server import VERSION


def requirements(experiment, target):
    door = experiment.build.door
    required = []
    for d in experiment.depths:
        if d == 0 and target == "closed":
            required.extend((p, QUARTZ, "closed_panel") for p in door.panel())
        elif target == "open" or d > 0:
            required.extend((p, AIR, "open_panel" if d == 0 else "passage") for p in door.panel(d))
            required.extend((p, QUARTZ, "open_frame" if d == 0 else "hallway_wall") for p in door.frame(d))
    return required


def first_difference(world, required):
    for p, expected, rule in required:
        actual = world.get(p, AIR)
        if actual != expected:
            return {"rule": rule, "pos": p, "expected": expected, "actual": actual}
    return None


def hitbox_corners(entity):
    bounds = entity["bounds"]
    lo = tuple(math.floor(v) for v in bounds[:3])
    hi = tuple(max(l, math.ceil(v) - 1) for v, l in zip(bounds[3:], lo))
    return lo, hi


def countable_hitbox(lo, hi, cavity):
    if cavity is None:
        return lo, hi
    clipped_lo = tuple(max(x, y) for x, y in zip(lo, cavity.lo))
    clipped_hi = tuple(min(x, y) for x, y in zip(hi, cavity.hi))
    return (clipped_lo, clipped_hi) if all(l <= h for l, h in zip(clipped_lo, clipped_hi)) else ()


def overlaps_passage(door, lo, hi, target="open"):
    a, b = door.local(lo), door.local(hi)
    intersects = all(min(l, h) <= 2 and max(l, h) >= 0 for l, h in zip(a[:2], b[:2]))
    return intersects and (target == "open" or max(a[2], b[2]) > 0)


def exposed_input(world, build):
    # The input device may occupy a recess. Follow connected air to the outside.
    todo = [build.input]
    seen = set(todo)
    while todo:
        p = todo.pop()
        if not build.extent.contains(p):
            return True
        for offset in DIRECTIONS.values():
            q = add(p, offset)
            if q not in seen and world.get(q, AIR) == AIR:
                todo.append(q)
                seen.add(q)
    return False


def clearance(moving_sticky):
    return {add(p, axis) for p in moving_sticky for axis in DIRECTIONS.values()}


def outside_vibrations(door, cavity, world, pos, radius):
    """A closed wool enclosure or distance can establish isolation without a manual review."""
    todo, seen = [pos], {pos}
    while todo:
        p = todo.pop()
        if not cavity.contains(p) or door.in_passage(p):
            return True
        for direction in DIRECTIONS.values():
            q = add(p, direction)
            if q in seen or math.dist(pos, q) > radius:
                continue
            seen.add(q)
            if not block_id(world.get(q, AIR)).endswith("_wool"):
                todo.append(q)
    return False


def item_totals(inventories, entities, monitored):
    stacks = [stack for slots in inventories.values() for stack in slots]
    for entity in entities:
        data = entity.get("nbt", {}).get("c", {})
        stacks.extend(data.get("Items", []))
    totals = Counter()
    for entry in stacks:
        stack = entry["c"]
        if stack["id"] in monitored:
            totals[stack["id"]] += stack.get("count", 1)
    return totals


SURROUND_REVIEW = "verify the surrounding layer can be installed around the entity in survival"


def measure_layout(open_pistons, active):
    layout = set()
    for p, state in open_pistons:
        if block_id(state) == "minecraft:piston_head":
            facing = DIRECTIONS[properties(state)["facing"]]
            if add(p, facing, -1) in active:
                layout.add(p)
        elif p in active:
            layout.add(p)
    return Box.around(layout).report() if layout else None


def evaluate(ex, trace):
    b, door, cavity = ex.build, ex.build.door, ex.cavity
    frames = trace["frames"]
    if trace["version"] != VERSION or len(frames) != ex.phases[-1][2] + 1:
        raise ValueError("wrong server version or incomplete trace")
    required = {s: requirements(ex, s) for s in ("open", "closed")}
    panel = set(door.panel())
    world, machine = {}, {}
    swept, wiring, active_pistons, open_pistons, sticky = set(), set(), set(), set(), set()
    phases = []
    review = set(b.review)
    entity_extent, swept_entities, open_entities = set(), set(), set()
    active_ai = set()
    inventories, previous_stock, loss = {}, None, Counter()

    def failure(tick, target, issue):
        return {"passed": False, "tick": tick, "target": target, "failure": issue, "phases": phases}

    for target, begin, end in ex.phases:
        entered, left = set(), set()
        consecutive = 0
        last_bad = None
        for tick in range(begin, end + 1):
            frame = frames[tick]
            if frame["tick"] != tick or frame["gameTime"] != tick:
                raise ValueError(f"incorrect tick in trace at {tick}")
            for key, state in frame["blocks"].items():
                p = tuple(map(int, key.split(",")))
                old = world.get(p, AIR)
                if tick and any(n in (lo, hi) for n, lo, hi in zip(p, ex.world.lo, ex.world.hi)):
                    return failure(tick, target, {"rule": "observation_boundary", "pos": p})
                if tick and (block_id(old) in PISTONS or block_id(state) in PISTONS):
                    active_pistons.add(p)
                if state == AIR:
                    world.pop(p, None)
                else:
                    world[p] = state
                if p == b.input or p in ex.fixture:
                    continue
                interior = door.in_passage(p)
                wall = door.in_wall(p)
                if cavity and not cavity.contains(p) and not interior and not wall:
                    if state != STONE:
                        return failure(tick, target, {"rule": "outside_cavity", "pos": p, "actual": state})
                    continue
                if state == AIR or (wall and state == QUARTZ):
                    machine.pop(p, None)
                else:
                    machine[p] = state
                    if not interior:
                        swept.add(p)
            if not frame["inputSupported"] or block_id(world.get(ex.probe, AIR)) != b.device:
                return failure(tick, target, {"rule": "input_support", "pos": ex.probe})
            if b.inventory_items:
                for key, value in frame.get("blockEntities", {}).items():
                    slots = value["nbt"]["c"].get("Items", []) if value else []
                    if slots:
                        inventories[key] = slots
                    else:
                        inventories.pop(key, None)
            for motion in frame["pistonMotions"]:
                if "base" in motion:
                    active_pistons.add(tuple(motion["base"]))
                    continue
                src, dst = tuple(motion["from"]), tuple(motion["to"])
                if not ex.world.contains(src) or not ex.world.contains(dst):
                    return failure(tick, target, {"rule": "observation_boundary", "pos": dst})
                for p in (src, dst):
                    if not door.in_passage(p) and not (door.in_wall(p) and motion["state"] == QUARTZ):
                        swept.add(p)
                if motion["state"] == QUARTZ:
                    entered.add(dst)
                    left.add(src)
                if block_id(motion["state"]) in SLIPPERY:
                    sticky.update((src, dst))
            issue = first_difference(world, required[target])
            for entity in frame["entities"]:
                # Include both ends of the actual pose-dependent vanilla hitbox.
                lo, hi = hitbox_corners(entity)
                eid = entity["type"]
                if entity.get("mobAI"):
                    active_ai.add(eid)
                    if cavity and eid == "minecraft:pufferfish" and tick == end:
                        reach = Box(lo, hi).padded(2)
                        if not (cavity.contains(reach.lo) and cavity.contains(reach.hi)) or overlaps_passage(door, reach.lo, reach.hi):
                            review.add("check whether a pufferfish reacting to an outside entity can disturb the door")
                elif tick == 0 and entity.get("mobAI") is False and not ex.disable_mob_ai:
                    review.add(f"check same-version survival construction of the AI-disabled mob {eid}")
                if not ex.world.contains(lo) or not ex.world.contains(hi):
                    return failure(tick, target, {"rule": "observation_boundary", "bounds": entity["bounds"]})
                if overlaps_passage(door, lo, hi, target):
                    if entity["invisible"] and tick > end - ex.protocol.hold:
                        review.add("check player passage and isolation of the invisible hallway entity")
                    elif not entity["invisible"]:
                        issue = issue or {"rule": "visible_entity", "type": entity["type"], "bounds": entity["bounds"]}
                open_sample = target == "open" and issue is None and tick > end - ex.protocol.hold
                if door.in_passage(lo) and door.in_passage(hi) and not open_sample:
                    continue
                entity_extent.update((lo, hi))
                if cavity and not (cavity.contains(lo) and cavity.contains(hi)):
                    # Section 4.2 permits a float overlap and an entity which
                    # stays within the surrounding layer while the door works.
                    if not all(cavity.padded(1).contains(p) for p in (lo, hi)):
                        return failure(tick, target, {"rule": "entity_crossed_surround", "type": entity["type"],
                                                     "bounds": entity["bounds"]})
                    if entity["blocksBuilding"]:
                        review.add(SURROUND_REVIEW)
                corners = countable_hitbox(lo, hi, cavity)
                swept_entities.update(corners)
                if open_sample:
                    open_entities.update(corners)
            if issue:
                if ex.idle and consecutive >= ex.protocol.hold:
                    return failure(tick, target, {"rule": "idle_changed", "mismatch": issue})
                last_bad = {"tick": tick, **issue}
                consecutive = 0
            else:
                consecutive += 1
                if target == "open" and tick > end - ex.protocol.hold:
                    wiring.update(machine)
                    wiring.add(b.support)
                    open_pistons.update((p, s) for p, s in machine.items() if block_id(s) in PISTONS)
            if ex.idle and b.inventory_items and tick == 0:
                previous_stock = item_totals(inventories, frame["entities"], b.inventory_items)
        first = end - consecutive + 1
        elapsed = first - begin + (1 if begin else 0)
        if consecutive < ex.protocol.hold or elapsed > ex.protocol.deadline:
            return failure(end, target, {"rule": "stable_window", "last_mismatch": last_bad,
                                         "consecutive_ticks": consecutive, "deadline": ex.protocol.deadline})
        if begin:
            moved = entered if target == "closed" else left
            if missing := panel - moved:
                return failure(end, target, {"rule": "piston_transport", "missing_cells": sorted(missing)})
        if not cavity and not exposed_input(world, b):
            return failure(end, target, {"rule": "input_surface", "pos": b.input})
        if b.inventory_items and target == b.start:
            stock = item_totals(inventories, frame["entities"], b.inventory_items)
            if previous_stock is not None:
                loss = previous_stock - stock
            previous_stock = stock
        if cavity:
            for xyz in frame.get("exposedSkySensors", []):
                p = tuple(xyz)
                review.add(f"check dependence on daylight or weather at {p}: {block_id(world[p])}")
            for p, state in machine.items():
                name = block_id(state)
                if name in {"minecraft:sculk_sensor", "minecraft:calibrated_sculk_sensor"}:
                    radius = 16 if name == "minecraft:calibrated_sculk_sensor" else 8
                    if outside_vibrations(door, cavity, world, p, radius):
                        review.add(f"check influence of outside vibrations on the sensor at {p}")
                if name == "minecraft:tripwire" and door.in_passage(p) and properties(state).get("attached") == "true":
                    review.add(f"check influence of the accessible tripwire at {p}")
        phases.append({"state": target, "input_tick": begin if begin else None, "settled_tick": first,
                       "elapsed_ticks": elapsed, "held_through": end})

    if loss:
        review.add("check replenishment after observed loss of " + ", ".join(sorted(loss)))
    details = {"active_mob_ai": sorted(active_ai)} if active_ai else {}
    if ex.idle:
        return {"passed": True, "phases": phases, **({"review": sorted(review)} if review else {}), **details}
    # The 4.2 swept envelope omits hardware while inside the passage in transit.
    # The layout and wiring measurements above come only from stable open frames.
    swept.update(wiring)
    needed = swept | clearance(sticky)
    if cavity:
        if outside := sorted(p for p in needed if not cavity.contains(p)):
            return failure(end, target, {"rule": "clearance_or_wiring_outside", "pos": outside[0]})
    # Try the solid wiring box first. An enclosing wall may demonstrate the
    # entity exception; also supply the full hitbox enclosure as a second trial.
    return {"passed": True, "phases": phases, "open_layout": measure_layout(open_pistons, active_pistons),
            "open_wiring": Box.around(wiring | open_entities).report(),
            "swept_wiring": Box.around(swept | swept_entities).report(),
            "with_entity_hitboxes": Box.around(needed | entity_extent).report(),
            "candidate_box": Box.around(needed).report(), "moving_slime_honey": sorted(sticky),
            "review": sorted(review), **details}
