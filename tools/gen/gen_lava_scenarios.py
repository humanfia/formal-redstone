#!/usr/bin/env python3
"""Writes the scenarios in which lava burns things, and one in which a TNT minecart explodes
among water.

    python3 tools/gen/gen_lava_scenarios.py

* `tests/scenarios/entity-fluid/fuzz-cart-05-basin`: the pending scenario
  `tests/pending/scenarios/entity-fluid/fuzz-cart-05` inside a basin of obsidian. There a TNT
  minecart explodes among water, the water runs out of the box of the scenario, and the test
  runner forgets what is outside the box; the basin keeps the water in view.
* `tests/scenarios/entity-fluid/cart-lava-<kind>`: a minecart of each kind falls into a pool of
  lava, which hurts it until it breaks and drops itself and its load; a TNT minecart is primed
  instead. `cart-lava-flow` has the lava one block deep and a minecart that rolls into it on
  the ground; `cart-lava-piston` has a piston push a minecart into the pool.
* `tests/scenarios/random-tick/lava-<what>`: lava gets random ticks next to wood, and sets fire
  to it (`LavaFluid.randomTick`), in each of the two ways it has.

The traces come from the real server: `tools/record.sh <directory>`.
"""
import json
import os

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")


def write(unit, name, scenario):
    out = os.path.join(root, "tests", "scenarios", unit)
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, name + ".json"), "w") as f:
        json.dump({"name": name, **scenario}, f, indent=1)
        f.write("\n")


POOL = [{"min": [0, 0, 0], "max": [4, 3, 4], "state": "minecraft:stone"},
        {"min": [1, 1, 1], "max": [3, 3, 3], "state": "minecraft:lava[level=0]"}]
CARTS = {
    "chest": ("minecraft:chest_minecart",
              '{Items:[{Slot:0b,id:"minecraft:stone",count:3},'
              '{Slot:5b,id:"minecraft:netherite_ingot",count:1}]}'),
    "hopper": ("minecraft:hopper_minecart", '{Items:[{Slot:1b,id:"minecraft:oak_planks",count:2}]}'),
    "tnt": ("minecraft:tnt_minecart", "{}"),
    "furnace": ("minecraft:furnace_minecart", "{}"),
    "moving": ("minecraft:minecart", "{Motion:[0.2d,0.0d,-0.1d]}"),
}
for kind, (type_, nbt) in CARTS.items():
    write("entity-fluid", f"cart-lava-{kind}",
          {"ticks": 60 if kind == "tnt" else 30,
           "box": {"min": [0, 0, 0], "max": [4, 7, 4]}, "fill": POOL, "blocks": [],
           "entities": [{"type": type_, "pos": [2.5, 6.0, 2.5], "nbt": nbt}]})

# Lava one block deep, and a minecart that slides into it over the floor.
write("entity-fluid", "cart-lava-flow",
      {"ticks": 30, "box": {"min": [0, 0, 0], "max": [8, 4, 4]},
       "fill": [{"min": [0, 0, 0], "max": [8, 0, 4], "state": "minecraft:stone"},
                {"min": [4, 1, 0], "max": [8, 1, 4], "state": "minecraft:stone"},
                {"min": [5, 1, 1], "max": [7, 1, 3], "state": "minecraft:lava[level=0]"}],
       "blocks": [],
       "entities": [{"type": "minecraft:minecart", "pos": [3.2, 2.0, 2.5],
                     "nbt": "{Motion:[0.35d,0.0d,0.0d]}"}]})

# A piston pushes a minecart off a ledge into the pool.
write("entity-fluid", "cart-lava-piston",
      {"ticks": 40, "box": {"min": [-3, 0, 0], "max": [4, 7, 4]},
       "fill": POOL + [{"min": [-3, 3, 0], "max": [-1, 3, 4], "state": "minecraft:stone"}],
       "blocks": [{"pos": [-2, 4, 2], "state": "minecraft:piston[extended=false,facing=east]"}],
       "entities": [{"type": "minecraft:minecart", "pos": [-0.5, 4.0, 2.5], "nbt": "{}"}],
       "actions": [{"tick": 4, "type": "set", "pos": [-3, 4, 2],
                    "state": "minecraft:redstone_block", "flags": 3}]})

# Random ticks of lava. The box is one chunk section wide; everything that can burn is in it.
BOX = {"min": [0, 0, 0], "max": [15, 8, 15]}
FLOOR = {"min": [0, 0, 0], "max": [15, 0, 15], "state": "minecraft:stone"}


def lava_cells(cells):
    return [{"pos": c, "state": "minecraft:lava[level=0]"} for c in cells]


# Wood in the layer of the lava: the tick without a pass sets fire to the air above it.
write("random-tick", "lava-planks",
      {"ticks": 40, "box": BOX, "settings": {"randomTickSpeed": 1500},
       "fill": [FLOOR, {"min": [4, 1, 4], "max": [10, 1, 10], "state": "minecraft:oak_planks"}],
       "blocks": lava_cells([[6, 1, 6], [8, 1, 8], [6, 1, 8], [8, 1, 6]]), "actions": []})

# Wood two blocks over the lava: the tick that climbs sets fire to the air under it.
write("random-tick", "lava-ceiling",
      {"ticks": 40, "box": BOX, "settings": {"randomTickSpeed": 1500},
       "fill": [FLOOR, {"min": [4, 1, 4], "max": [10, 1, 10], "state": "minecraft:stone"},
                {"min": [4, 3, 4], "max": [10, 3, 10], "state": "minecraft:oak_log[axis=y]"}],
       "blocks": lava_cells([[6, 1, 6], [8, 1, 8], [6, 1, 8], [8, 1, 6]]), "actions": []})

# Glass over the lava stops the climb; wood beside the glass does not burn from there.
write("random-tick", "lava-glass",
      {"ticks": 40, "box": BOX, "settings": {"randomTickSpeed": 1500},
       "fill": [FLOOR, {"min": [4, 1, 4], "max": [10, 1, 10], "state": "minecraft:stone"},
                {"min": [4, 2, 4], "max": [10, 2, 10], "state": "minecraft:glass"},
                {"min": [4, 3, 4], "max": [10, 3, 10], "state": "minecraft:oak_planks"}],
       "blocks": lava_cells([[6, 1, 6], [8, 1, 8], [6, 1, 8], [8, 1, 6]]) +
       [{"pos": [7, 2, 7], "state": "minecraft:air"}], "actions": []})

# The pending scenario `fuzz-cart-05` in a basin: a floor one block under its own, and walls.
with open(os.path.join(root, "tests", "pending", "scenarios", "entity-fluid",
                       "fuzz-cart-05.json")) as f:
    basin = json.load(f)
del basin["name"]
basin["box"] = {"min": [-4, -1, -4], "max": [9, 8, 9]}
basin["fill"] = [
    {"min": [-4, -1, -4], "max": [9, -1, 9], "state": "minecraft:obsidian"},
    {"min": [-4, 0, -4], "max": [9, 7, -4], "state": "minecraft:obsidian"},
    {"min": [-4, 0, 9], "max": [9, 7, 9], "state": "minecraft:obsidian"},
    {"min": [-4, 0, -4], "max": [-4, 7, 9], "state": "minecraft:obsidian"},
    {"min": [9, 0, -4], "max": [9, 7, 9], "state": "minecraft:obsidian"},
] + basin["fill"]
write("entity-fluid", "fuzz-cart-05-basin", basin)
print("written")
