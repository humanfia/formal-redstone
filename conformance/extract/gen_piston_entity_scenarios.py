#!/usr/bin/env python3
"""Writes the scenarios of `conformance/data/scenarios/piston-entity`: pistons that move primed TNT,
minecarts and experience orbs.

    python3 conformance/extract/gen_piston_entity_scenarios.py

* `slime-<entity>-<direction>`: a sticky piston with a slime block launches the entity that
  lies in front of the slime block.
* `honey-cart-<direction>`: a honey block that moves sideways takes along the minecart on it.
* `block-orb-<direction>`: a block pushes an experience orb.
* `tnt-into-water*`: a block pushes primed TNT into a pool of water.
* `duper-core*`: the core of a TNT duper. A piston pushes a slime block with a TNT block in
  front of it; the TNT stands on a redstone block that has not told it so. A second slime
  block carries a block that pushes away the support of a dead coral wall fan above the TNT:
  the fan breaks, the TNT is told, is primed and leaves its cell, and the piston, which made
  its list of blocks before, still moves a TNT block.

The traces come from the real server: `conformance/recorder/record.sh conformance/data/scenarios/piston-entity`.
"""
import json
import os

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
out = os.path.join(root, "conformance", "data", "scenarios", "piston-entity")
os.makedirs(out, exist_ok=True)

STEP = {"east": (1, 0, 0), "west": (-1, 0, 0), "south": (0, 0, 1), "north": (0, 0, -1),
        "up": (0, 1, 0), "down": (0, -1, 0)}
BOX = {"min": [-2, 2, -2], "max": [10, 10, 10]}


def add(p, d, n=1):
    return [p[0] + n * d[0], p[1] + n * d[1], p[2] + n * d[2]]


def write(name, ticks, fill, blocks, entities, actions, box=BOX):
    scenario = {"name": name, "ticks": ticks, "box": box, "fill": fill,
                "blocks": [{"pos": p, "state": s} for p, s in blocks],
                "entities": entities, "actions": actions}
    with open(os.path.join(out, name + ".json"), "w") as f:
        json.dump(scenario, f, indent=1)
        f.write("\n")


def pulse(pos, on=6, off=14):
    return [{"tick": on, "type": "set", "pos": pos, "state": "minecraft:redstone_block",
             "flags": 3},
            {"tick": off, "type": "destroy", "pos": pos, "drop": False}]


def floor(y=3, state="minecraft:obsidian"):
    return [{"min": [0, y, 0], "max": [8, y, 8], "state": state}]


ENTITIES = {
    "tnt": ("minecraft:tnt", "{fuse:400}"),
    "cart": ("minecraft:minecart", "{}"),
    "tnt-cart": ("minecraft:tnt_minecart", "{}"),
}

# A sticky piston with a slime block, and the entity in front of the slime block.
for entity, (kind, nbt) in ENTITIES.items():
    for direction in ["east", "west", "north", "south", "down"]:
        if entity == "tnt-cart" and direction != "east":
            continue
        d = STEP[direction]
        piston = [4, 8, 4] if direction == "down" else [4, 4, 4]
        slime = add(piston, d)
        cell = add(piston, d, 2)
        fills = floor()
        if direction == "down":
            # the entity stands on a floor one block under the slime block
            fills = floor(cell[1] - 1)
        write(f"slime-{entity}-{direction}", 40, fills,
              [(piston, f"minecraft:sticky_piston[extended=false,facing={direction}]"),
               (slime, "minecraft:slime_block")],
              [{"type": kind, "pos": [cell[0] + 0.5, float(cell[1]), cell[2] + 0.5],
                "nbt": nbt}],
              pulse(add(piston, d, -1)))

# A honey block that moves sideways, with a minecart on it.
for direction in ["east", "west", "north", "south"]:
    d = STEP[direction]
    piston = [4, 4, 4]
    honey = add(piston, d)
    write(f"honey-cart-{direction}", 32, floor(),
          [(piston, f"minecraft:sticky_piston[extended=false,facing={direction}]"),
           (honey, "minecraft:honey_block")],
          [{"type": "minecraft:minecart", "pos": [honey[0] + 0.5, 5.0, honey[2] + 0.5],
            "nbt": "{}"}],
          pulse(add(piston, d, -1)))

# A block that pushes an experience orb.
for direction in ["east", "up"]:
    d = STEP[direction]
    piston = [4, 4, 4]
    cell = add(piston, d, 2)
    write(f"block-orb-{direction}", 24, floor(state="minecraft:stone"),
          [(piston, f"minecraft:piston[extended=false,facing={direction}]"),
           (add(piston, d), "minecraft:stone")],
          [{"type": "minecraft:experience_orb",
            "pos": [cell[0] + 0.5, float(cell[1]), cell[2] + 0.5], "nbt": "{Value:3s}"}],
          pulse(add(piston, d, -1)))

# Primed TNT pushed into a pool of water: the pool is two blocks long, one deep, and walled.
for name, fuse, ticks in [("tnt-into-water", 400, 40), ("tnt-into-water-explodes", 30, 40)]:
    fills = floor(state="minecraft:stone") + [
        {"min": [6, 4, 3], "max": [8, 4, 5], "state": "minecraft:stone"},
        {"min": [6, 4, 4], "max": [7, 4, 4], "state": "minecraft:water[level=0]"},
    ]
    write(name, ticks, fills,
          [([3, 4, 4], "minecraft:piston[extended=false,facing=east]"),
           ([4, 4, 4], "minecraft:stone")],
          [{"type": "minecraft:tnt", "pos": [5.5, 4.0, 4.5], "nbt": f"{{fuse:{fuse}}}"}],
          pulse([2, 4, 4]))

# The core of a TNT duper (see the docstring).
for name, ticks in [("duper-core", 30), ("duper-core-explodes", 110)]:
    write(name, ticks, floor(),
          [([4, 4, 4], "minecraft:piston[extended=false,facing=east]"),
           ([5, 4, 4], "minecraft:slime_block"),
           ([6, 4, 4], "minecraft:tnt[unstable=false]"),
           ([6, 3, 4], "minecraft:redstone_block"),
           ([5, 4, 5], "minecraft:slime_block"),
           ([5, 5, 5], "minecraft:stone"),
           ([6, 5, 5], "minecraft:stone"),
           ([6, 5, 4], "minecraft:dead_tube_coral_wall_fan[facing=north,waterlogged=false]")],
          [], pulse([3, 4, 4], off=20))
print("written to", os.path.relpath(out, root))

# Primed TNT meets the entities that stand in its way (`conformance/data/scenarios/entity-collisions`):
# it lands on a boat and on a shulker, and slides into them.
out = os.path.join(root, "conformance", "data", "scenarios", "entity-collisions")
OBSTACLES = {"boat": ("minecraft:oak_boat", "{NoGravity:1b}"),
             "shulker": ("minecraft:shulker", "{NoAI:1b}")}
for obstacle, (kind, nbt) in OBSTACLES.items():
    ground = [{"min": [0, 0, 0], "max": [7, 0, 7], "state": "minecraft:stone"}]
    box = {"min": [0, 0, 0], "max": [7, 5, 7]}
    height = 2.0 if obstacle == "boat" else 1.0
    write(f"tnt-falls-onto-{obstacle}", 60, ground, [],
          [{"type": kind, "pos": [3.5, height, 3.5], "nbt": nbt},
           {"type": "minecraft:tnt", "pos": [3.5, 4.5, 3.5], "nbt": "{fuse:400}"},
           {"type": "minecraft:tnt", "pos": [4.6, 3.6, 2.5], "nbt": "{fuse:400}"},
           {"type": "minecraft:tnt", "pos": [6.2, 4.0, 6.2], "nbt": "{fuse:400}"}], [], box)
    write(f"tnt-slides-into-{obstacle}", 60, ground, [],
          [{"type": kind, "pos": [3.5, 1.0, 3.5], "nbt": nbt},
           {"type": "minecraft:tnt", "pos": [1.0, 1.0, 3.5],
            "nbt": "{fuse:400,Motion:[0.3d,0.0d,0.0d]}"},
           {"type": "minecraft:tnt", "pos": [3.4, 1.0, 6.4],
            "nbt": "{fuse:400,Motion:[0.0d,0.0d,-0.3d]}"},
           {"type": "minecraft:tnt", "pos": [6.3, 1.3, 3.2],
            "nbt": "{fuse:400,Motion:[-0.25d,0.1d,0.02d]}"}], [], box)
print("written to", os.path.relpath(out, root))
