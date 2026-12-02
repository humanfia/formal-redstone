"""Geometry, Redstone Bench submissions and input fixtures for a regular vertical 3x3 door."""

from dataclasses import dataclass
from itertools import product
import json
import math
from pathlib import Path
import re


TASK = json.loads(Path(__file__).with_name("task.json").read_text(encoding="utf-8"))
AIR = "minecraft:air"
QUARTZ = "minecraft:quartz_block"
STONE = "minecraft:stone"
SLIPPERY = {"minecraft:slime_block", "minecraft:honey_block"}
PISTONS = {"minecraft:piston", "minecraft:sticky_piston", "minecraft:piston_head"}
DIRECTIONS = {"down": (0, -1, 0), "up": (0, 1, 0), "north": (0, 0, -1),
              "south": (0, 0, 1), "west": (-1, 0, 0), "east": (1, 0, 0)}
STATE = re.compile(r"minecraft:[a-z0-9_]+(?:\[[a-z0-9_]+=[a-z0-9_]+(?:,[a-z0-9_]+=[a-z0-9_]+)*\])?")
TECHNICAL = set("command_block repeating_command_block chain_command_block structure_block "
                "structure_void jigsaw barrier light test_block test_instance_block".split())
SURVIVAL_LOCATION = {"bedrock", "end_portal_frame", "end_gateway", "end_portal",
                     "reinforced_deepslate", "budding_amethyst"}
BUTTONS = {"minecraft:" + wood + "_button" for wood in
           "oak spruce birch jungle acacia dark_oak mangrove cherry pale_oak bamboo crimson warped".split()}
DEVICES = BUTTONS | {"minecraft:stone_button", "minecraft:lever"}


class Review(ValueError):
    """A submission needs a representation or a survival review beyond this runner."""


def position(value):
    if not isinstance(value, (list, tuple)) or len(value) != 3 or any(type(i) is not int for i in value):
        raise ValueError(f"expected three integer block coordinates, got {value!r}")
    return tuple(value)


def add(p, d, n=1):
    return tuple(a + n * b for a, b in zip(p, d))


def block_id(state):
    return state.partition("[")[0]


def properties(state):
    return dict(re.findall(r"(\w+)=(\w+)", state))


@dataclass(frozen=True)
class Box:
    lo: tuple
    hi: tuple

    @classmethod
    def around(cls, points):
        axes = list(zip(*points))
        if not axes:
            raise ValueError("cannot measure an empty set of blocks")
        return cls(tuple(map(min, axes)), tuple(map(max, axes)))

    @classmethod
    def parse(cls, obj):
        box = cls(position(obj["min"]), position(obj["max"]))
        if any(l > h for l, h in zip(box.lo, box.hi)):
            raise ValueError("box min must be <= max on every axis")
        return box

    def contains(self, p):
        return all(l <= i <= h for i, l, h in zip(p, self.lo, self.hi))

    def padded(self, n):
        return Box(tuple(v - n for v in self.lo), tuple(v + n for v in self.hi))

    def dimensions(self):
        return tuple(b - a + 1 for a, b in zip(self.lo, self.hi))

    def report(self):
        dims = self.dimensions()
        return {"min": self.lo, "max": self.hi, "dimensions": dims, "volume": math.prod(dims)}

    def fill(self, state):
        return {"min": self.lo, "max": self.hi, "state": state}


@dataclass(frozen=True)
class Doorway:
    origin: tuple
    front: str

    @property
    def normal(self):
        return DIRECTIONS[self.front]

    def cell(self, width, height, depth=0):
        x, y, z = self.origin
        across = (0, 0, 1) if self.normal[0] else (1, 0, 0)
        return add(add((x, y + height, z), across, width), self.normal, depth)

    def local(self, p):
        x, y, z = (a - b for a, b in zip(p, self.origin))
        nx, _, nz = self.normal
        return (z if nx else x), y, nx * x + nz * z

    def layers(self, box):
        ends = sorted([self.local(box.lo)[2], self.local(box.hi)[2]])
        return range(ends[0], ends[1] + 1)

    def panel(self, depth=0):
        return (self.cell(u, v, depth) for u, v in product(range(3), repeat=2))

    def frame(self, depth=0):
        for i in range(3):
            for u, v in ((i, -1), (i, 3), (-1, i), (3, i)):
                yield self.cell(u, v, depth)

    def in_passage(self, p):
        u, v, _ = self.local(p)
        return 0 <= u < 3 and 0 <= v < 3

    def in_wall(self, p):
        u, v, _ = self.local(p)
        return (u in (-1, 3) and 0 <= v < 3) or (v in (-1, 3) and 0 <= u < 3)


class Build:
    def __init__(self, data):
        if not isinstance(data, dict) or not isinstance(data.get("blocks"), list) or not data["blocks"]:
            raise ValueError("submission needs a nonempty blocks list")
        allowed = {"start", "placement", "input", "blocks", "door", "frame_fill", "contained_box",
                   "entities", "survival_evidence"}
        if extra := data.keys() - allowed:
            raise ValueError(f"unknown submission fields: {sorted(extra)}")
        door = data.get("door", {})
        if not isinstance(door, dict) or door.keys() - {"origin", "front"}:
            raise ValueError("door accepts origin and front")
        self.door = Doorway(position(door.get("origin", TASK["opening"][0])), door.get("front", "north"))
        if self.door.front not in ("north", "south", "west", "east"):
            raise ValueError("a DOOR has a horizontal passage and a cardinal front")
        self.start = data.get("start", "open")
        self.placement = data.get("placement", "normal")
        if self.start not in ("closed", "open") or self.placement not in ("raw", "normal"):
            raise ValueError("expected start open/closed and placement normal/raw")
        self.input = position(data["input"])
        self.cells = {}
        self.block_data = {}
        self.inventory_items = set()
        self.review = []
        self.evidence = data.get("survival_evidence", "")
        if not isinstance(self.evidence, str):
            raise ValueError("survival_evidence must be text")
        for entry in data["blocks"]:
            if not isinstance(entry, dict) or entry.keys() - {"pos", "state", "nbt", "inventory"}:
                raise ValueError("each block needs pos and state")
            p, state = position(entry["pos"]), entry["state"]
            if not isinstance(state, str) or not STATE.fullmatch(state):
                raise ValueError(f"invalid block state at {p}")
            name = block_id(state).removeprefix("minecraft:")
            if name in TECHNICAL:
                raise ValueError(f"creative/operator block at {p}: {name}")
            if "nbt" in entry or name in {"moving_piston", "spawner", "trial_spawner"}:
                raise Review(f"block entity construction needs review at {p}: {state}")
            if "inventory" in entry:
                sizes = {"chest": 27, "trapped_chest": 27, "barrel": 27, "hopper": 5,
                         "dispenser": 9, "dropper": 9, "crafter": 9}
                if name not in sizes:
                    raise Review(f"inventory for {name} needs review")
                items, slots = [], set()
                for stack in entry["inventory"]:
                    slot, item, count = stack["slot"], stack["item"], stack["count"]
                    if (type(slot) is not int or not 0 <= slot < sizes[name] or slot in slots or
                            type(count) is not int or not 1 <= count <= 99 or
                            not isinstance(item, str) or not re.fullmatch(r"minecraft:[a-z0-9_]+", item)):
                        raise ValueError(f"invalid or duplicate inventory slot at {p}")
                    item_name = item.removeprefix("minecraft:")
                    if item_name in TECHNICAL or item_name == "command_block_minecart":
                        raise ValueError(f"operator item at {p}: {item}")
                    if (item_name in SURVIVAL_LOCATION or item_name.endswith("_spawn_egg")
                            or item_name.startswith("infested_") or item_name in {
                                "spawner", "trial_spawner", "vault", "debug_stick", "knowledge_book",
                                "petrified_oak_slab", "frogspawn"}):
                        self.review.append(f"check same-version survival availability of {item} at {p}")
                    slots.add(slot)
                    self.inventory_items.add(item)
                    items.append(f'{{Slot:{slot}b,id:"{item}",count:{count}}}')
                self.block_data[p] = "{Items:[" + ",".join(items) + "]}"
            if name in SURVIVAL_LOCATION:
                self.review.append(f"check same-version survival construction at {p}: {name}")
            if p in self.cells:
                raise ValueError(f"duplicate block at {p}")
            self.cells[p] = state
        self.entities = []
        for ent in data.get("entities", []):
            if not isinstance(ent, dict) or ent.keys() - {"type", "pos", "data"}:
                raise Review("entity setup supports type, pos and typed data")
            eid, point = ent["type"], ent["pos"]
            if not isinstance(point, list) or len(point) != 3 or not all(type(i) in (int, float) and math.isfinite(i) for i in point):
                raise ValueError("entity pos must be three finite numbers")
            if not isinstance(eid, str) or not re.fullmatch(r"minecraft:[a-z0-9_]+", eid):
                raise ValueError("invalid entity type")
            if eid in {"minecraft:command_block_minecart", "minecraft:command_block", "minecraft:player",
                       "minecraft:block_display", "minecraft:text_display", "minecraft:item_display",
                       "minecraft:interaction", "minecraft:marker"}:
                raise ValueError("operator command entity")
            flags = ent.get("data", {})
            if not isinstance(flags, dict) or flags.keys() - {"NoAI", "NoGravity", "Silent"} or any(type(v) is not bool for v in flags.values()):
                raise Review("supported entity data are Boolean NoAI, NoGravity and Silent")
            for key in ("NoGravity", "Silent"):
                if flags.get(key):
                    self.review.append(f"check survival construction of {eid} with {key} at {point}")
            if eid in {"minecraft:spawner_minecart", "minecraft:giant", "minecraft:illusioner"}:
                self.review.append(f"check same-version survival construction of {eid} at {point}")
            nbt = "{" + ",".join(f"{k}:{int(v)}b" for k, v in flags.items()) + "}"
            self.entities.append({"type": eid, "pos": point, "nbt": nbt})
        self.frame_fill = set(map(position, data.get("frame_fill", [])))
        for p in self.frame_fill:
            if not self.door.in_wall(p) or self.cells.get(p, AIR) != AIR:
                raise ValueError(f"frame_fill must be a vacant hallway wall cell: {p}")
            self.cells.pop(p, None)
        state = self.cells.get(self.input, "")
        self.device = block_id(state)
        if self.device not in DEVICES:
            raise ValueError("input must identify a lever, stone button or wooden button")
        props = properties(state)
        face = props.get("face", "wall")
        self.outward = {"floor": "up", "ceiling": "down", "wall": props.get("facing", "north")}.get(face)
        if self.outward not in DIRECTIONS:
            raise ValueError("invalid input attachment")
        self.support = add(self.input, DIRECTIONS[self.outward], -1)
        if self.device == "minecraft:lever" and "powered" not in props:
            props["powered"] = str(self.start == "closed").lower()
            self.cells[self.input] = self.device + "[" + ",".join(f"{k}={v}" for k, v in sorted(props.items())) + "]"
        bodies = [p for p in self.cells if p != self.input and self.cells[p] != AIR]
        self.extent = Box.around([*bodies, *self.door.panel(), *self.frame_fill,
                                 *(tuple(map(math.floor, e["pos"])) for e in self.entities)])
        self.claim = Box.parse(data["contained_box"]) if "contained_box" in data else None
        if not any(block_id(s) in PISTONS - {"minecraft:piston_head"} for s in self.cells.values()):
            raise ValueError("submission has no piston base")
        if self.placement == "raw":
            for p, s in self.cells.items():
                if block_id(s) != "minecraft:piston_head":
                    continue
                props = properties(s)
                facing = props.get("facing", "north")
                if facing not in DIRECTIONS:
                    raise ValueError(f"invalid piston head facing at {p}")
                behind = self.cells.get(add(p, DIRECTIONS[facing], -1), AIR)
                base_id = "minecraft:sticky_piston" if props.get("type") == "sticky" else "minecraft:piston"
                base_props = properties(behind)
                if (block_id(behind) != base_id or base_props.get("facing", "north") != facing
                        or base_props.get("extended") != "true"):
                    self.review.append(f"check survival provenance of the detached piston head at {p}")
