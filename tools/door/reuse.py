"""Compare like door states over complete cycles, without requiring identical world saves."""

from collections import Counter, defaultdict
import math
import struct


def held_items(tag):
    """Actual stored/equipped stacks; recipes, loot tables and passenger copies are not stock."""
    data = tag.get("c", {})
    for key in ("Items", "Inventory", "inventory", "HandItems", "ArmorItems", "ArmorDropItem"):
        items = data.get(key, [])
        if isinstance(items, list):
            yield from items
    for key in ("Item", "item", "Book", "book", "RecordItem", "record_item", "SaddleItem", "ArmorItem",
                "body_armor_item", "saddle", "DecorItem"):
        if isinstance(data.get(key), dict):
            yield data[key]
    yield from data.get("equipment", {}).get("c", {}).values()


def item_counts(stacks):
    counts = Counter()
    for entry in stacks:
        stack = entry.get("c", {})
        item = stack.get("id")
        if not isinstance(item, str):
            continue
        count = stack.get("count", 1)
        counts[("stock", item)] += count
        components = stack.get("components", {}).get("c", {})
        damage = components.get("minecraft:damage", 0)
        if isinstance(damage, int) and damage:
            counts[("wear", item)] -= damage * count
        nested = [slot["c"]["item"] for slot in components.get("minecraft:container", [])]
        for key in ("minecraft:bundle_contents", "minecraft:charged_projectiles"):
            nested.extend(components.get(key, []))
        if nested:
            counts.update(item_counts(nested))
    return counts


def repeated_loss(values):
    """Two outstanding decreases below a previous level, allowing a whole period to replenish."""
    for period in range(2, len(values) // 2 + 1):
        last = values[-period:]
        if len(set(last)) > 1 and last == values[-2 * period:-period]:
            return False
    peak = low = values[0]
    decreases = 0
    for value in values[1:]:
        if value >= peak:
            peak = low = value
            decreases = 0
        elif value < low:
            decreases += 1
            low = value
    return decreases >= 2


class Reuse:
    def __init__(self):
        self.blocks = {}
        self.samples = defaultdict(list)

    def update(self, changes):
        for pos, block in changes.items():
            counts = item_counts(held_items(block["nbt"])) if block else None
            if counts:
                self.blocks[pos] = counts
            else:
                self.blocks.pop(pos, None)

    def sample(self, phase, entities, machine):
        amounts = Counter()
        positions = {}
        def add_holder(holder, counts):
            for (kind, item), value in counts.items():
                amounts[kind, item, "all"] += value
                amounts[kind, item, holder] += value
        for holder, counts in self.blocks.items():
            add_holder(holder, counts)
        for entity in entities:
            eid = entity["type"]
            holder = "loose items" if eid == "minecraft:item" else f"{eid} #{entity.get('index')}"
            add_holder(holder, item_counts(held_items(entity.get("nbt", {}))))
            if not entity.get("mobAI") and "index" in entity and "pos" in entity:
                positions[f"{eid} #{entity['index']}"] = tuple(struct.unpack(">d", bytes.fromhex(v))[0] for v in entity["pos"])
        for state in machine.values():
            block = state.partition("[")[0]
            if block not in {"minecraft:piston_head", "minecraft:moving_piston"}:
                amounts["blocks", block, "wiring"] += 1
        self.samples[phase].append((amounts, positions))

    def assessment(self, idle):
        warnings = set()
        extend = 0
        for samples in self.samples.values():
            amounts, positions = zip(*samples)
            for key in set().union(*amounts):
                values = [a[key] for a in amounts]
                if not repeated_loss(values):
                    continue
                kind, item, holder = key
                # Three empty endpoints enclose two actual operations with this supply exhausted.
                if not idle and kind == "stock" and values[-3:] == [0, 0, 0]:
                    continue
                warnings.add(f"check unlimited use: repeated {kind} loss for {item} at {holder}")
                if not idle and kind == "stock":
                    rate = (max(values) - values[-1]) / (len(values) - 1)
                    if rate > 0:
                        extend = max(extend, len(values) + math.ceil(values[-1] / rate) + 3)
            for holder in set(positions[0]).intersection(*positions[1:]):
                if len(positions) < 4:
                    continue
                for axis in zip(*(p[holder] for p in positions)):
                    steps = [b - a for a, b in zip(axis, axis[1:])]
                    if all(s > 0 for s in steps) or all(s < 0 for s in steps):
                        warnings.add(f"check unlimited use: repeated positional drift of {holder}")
                        break
        return warnings, extend
