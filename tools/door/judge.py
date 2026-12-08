"""Score observations from the vanilla recorder. No redstone physics is simulated here."""

import math

from model import AIR, DIRECTIONS, PISTONS, QUARTZ, SLIPPERY, STONE, Box, add, block_id, properties
from reuse import Reuse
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


def outside_passage_corners(door, cells):
    """Corners bounding the portion of a hitbox outside the 3x3 tunnel."""
    if not cells:
        return ()
    lo, hi = cells
    if not overlaps_passage(door, lo, hi):
        return lo, hi
    # Subtract the 3x3 tunnel. Each remaining slab has the full depth of the box.
    corners = []
    for axis in (1, 2 if door.normal[0] else 0):
        first = door.origin[axis]
        if lo[axis] < first:
            corners.extend((lo, hi[:axis] + (first - 1,) + hi[axis + 1:]))
        if hi[axis] >= first + 3:
            corners.extend((lo[:axis] + (first + 3,) + lo[axis + 1:], hi))
    return corners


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
    """Identify sensors whose listening radius reaches the passage or the enclosure exterior."""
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
    observations = set(frames[0].get("initialObservations", []))
    visit_sources = set()
    entity_extent, swept_entities, open_entities = set(), set(), set()
    outside_entity = None
    active_ai = set()
    daylight = set()
    loose_at_rest = False
    reuse = Reuse()

    def failure(tick, target, issue):
        if outside_entity:
            tick, target, eid, bounds = outside_entity
            required_box = Box.around([cavity.lo, cavity.hi, *swept_entities])
            issue = {"rule": "entity_hitbox_outside", "type": eid, "bounds": bounds,
                     "required_box": required_box.report()}
        return {"passed": False, "tick": tick, "target": target, "failure": issue, "phases": phases}

    for target, begin, end in ex.phases:
        entered, left = set(), set()
        consecutive = 0
        last_bad = None
        settled_entities, settled_extent = set(), set()
        settled_outside = None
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
            reuse.update(frame.get("blockEntities", {}))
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
            poses = [(entity, hitbox_corners(entity), True) for entity in frame["entities"]]
            for entity, (lo, hi), _ in poses:
                eid = entity["type"]
                if entity.get("mobAI"):
                    active_ai.add(eid)
                    if cavity and eid == "minecraft:pufferfish" and tick == end:
                        reach = Box(lo, hi).padded(2)
                        if not (cavity.contains(reach.lo) and cavity.contains(reach.hi)) or overlaps_passage(door, reach.lo, reach.hi):
                            visit_sources.add(lo)
                if overlaps_passage(door, lo, hi, target):
                    if not entity["invisible"] or entity["collidesWithPlayer"]:
                        rule = "visible_entity" if not entity["invisible"] else "player_collision"
                        issue = issue or {"rule": rule, "type": eid, "bounds": entity["bounds"]}
            poses.extend((entity, hitbox_corners(entity), consecutive > 0)
                         for entity in frame.get("entityMotions", ()))
            if issue:
                settled_entities.clear()
                settled_extent.clear()
                settled_outside = None
            for entity, (lo, hi), during_settled in poses:
                if not ex.world.contains(lo) or not ex.world.contains(hi):
                    return failure(tick, target, {"rule": "observation_boundary", "bounds": entity["bounds"]})
                native = entity["hitboxCells"]
                cells = (tuple(native[:3]), tuple(native[3:])) if native else ()
                bounds = entity["bounds"]
                raw = (lo, hi) if all(a < b for a, b in zip(bounds[:3], bounds[3:])) else ()
                # Measure outside the tunnel on every tick, even if the enclosure still operates.
                corners = outside_passage_corners(door, cells)
                swept_entities.update(corners)
                entity_extent.update(outside_passage_corners(door, raw))
                if cavity and not outside_entity and any(not cavity.contains(p) for p in corners):
                    outside_entity = (tick, target, entity["type"], entity["bounds"])
                if target == "open" and issue is None and during_settled:
                    settled_entities.update(cells)
                    settled_extent.update(raw)
                    if cavity and not settled_outside and any(not cavity.contains(p) for p in cells):
                        settled_outside = (tick, target, entity["type"], entity["bounds"])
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
            if tick == end and any(e["type"] in {"minecraft:item", "minecraft:experience_orb"} for e in frame["entities"]):
                loose_at_rest = True
            if (tick == end or (ex.wait_phase == (target, begin, end) and consecutive >= ex.protocol.hold and
                                (tick - begin) % max(1, (end - begin) // 4) == 0)):
                reuse.sample(target, frame["entities"], machine)
        first = end - consecutive + 1
        elapsed = first - begin + (1 if begin else 0)
        if consecutive < ex.protocol.hold or elapsed > ex.protocol.deadline:
            return failure(end, target, {"rule": "stable_window", "last_mismatch": last_bad,
                                         "consecutive_ticks": consecutive, "deadline": ex.protocol.deadline})
        # The final uninterrupted settled-open interval includes the whole hitbox.
        swept_entities.update(settled_entities)
        open_entities.update(settled_entities)
        entity_extent.update(settled_extent)
        outside_entity = outside_entity or settled_outside
        if begin:
            moved = entered if target == "closed" else left
            if missing := panel - moved:
                return failure(end, target, {"rule": "piston_transport", "missing_cells": sorted(missing)})
        if not cavity and not exposed_input(world, b):
            return failure(end, target, {"rule": "input_surface", "pos": b.input})
        if cavity:
            for xyz in frame.get("exposedSkySensors", []):
                p = tuple(xyz)
                if block_id(world.get(p, AIR)) == "minecraft:daylight_detector":
                    daylight.add(p)
            for p, state in machine.items():
                name = block_id(state)
                if name in {"minecraft:sculk_sensor", "minecraft:calibrated_sculk_sensor"}:
                    radius = 16 if name == "minecraft:calibrated_sculk_sensor" else 8
                    if outside_vibrations(door, cavity, world, p, radius):
                        visit_sources.add(p)
                if name == "minecraft:tripwire" and door.in_passage(p) and properties(state).get("attached") == "true":
                    visit_sources.add(p)
        phases.append({"state": target, "input_tick": begin if begin else None, "settled_tick": first,
                       "elapsed_ticks": elapsed, "held_through": end})

    if outside_entity:
        return failure(end, target, None)
    reuse_concerns, extend = reuse.assessment(ex.idle)
    observations.update(reuse_concerns)
    details = {"active_mob_ai": sorted(active_ai)} if active_ai else {}
    if observations:
        details["observations"] = sorted(observations)
    if visit_sources:
        details["visit_sources"] = sorted(visit_sources)
    if daylight:
        details["exposed_daylight_detectors"] = sorted(daylight)
    if cavity and any(f.get("randomlyTickingBlocks") for f in frames):
        details["randomly_ticking_blocks"] = True
    if extend:
        details["test_through_depletion_cycles"] = extend
    if loose_at_rest:
        details["loose_entity_at_rest"] = True
    if ex.idle:
        return {"passed": True, "phases": phases, **details}
    # The 4.2 swept envelope omits hardware while inside the passage in transit.
    # The layout and wiring measurements above come only from stable open frames.
    swept.update(wiring)
    needed = swept | clearance(sticky)
    if cavity:
        if outside := sorted(p for p in needed if not cavity.contains(p)):
            return failure(end, target, {"rule": "clearance_or_wiring_outside", "pos": outside[0]})
    if swept_entities:
        details["entity_box"] = Box.around(swept_entities).report()
    if entity_extent != swept_entities and entity_extent:
        details["raw_entity_box"] = Box.around(entity_extent).report()
    return {"passed": True, "phases": phases, "open_layout": measure_layout(open_pistons, active_pistons),
            "open_wiring": Box.around(wiring | open_entities).report(),
            "swept_wiring": Box.around(swept | swept_entities).report(),
            "with_entity_hitboxes": Box.around(needed | entity_extent).report(),
            "candidate_box": Box.around(needed | swept_entities).report(), "moving_slime_honey": sorted(sticky), **details}
