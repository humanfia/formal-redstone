#!/usr/bin/env python3
"""Writes random scenarios of waterlogged blocks that are not full cubes next to flowing water
(tests/FORMAT.md): the unit `fluid-waterlogged`.

    tests/palettes/waterlogged_flow_gen.py tests/scenarios/fluid-waterlogged [count] [seed]

The output is a function of this file, the arguments and the block dump
($MC_HOME/reports/blockdump.json), which is only used to check that every block state is written
in full.

Every world is a basin of stone, walls higher than any water gets: the test runner forgets what
lies outside the box after every tick, so water that left the box would be lost to the model
(this is what kept the first version of `tests/scenarios/sensor/dd-roof-rod-water`, without
walls, from agreeing). Inside, two layers hold waterlogged blocks (rods in every direction, chains, slabs,
stairs, trapdoors, walls, fences, bars, panes, lanterns, candles, sea pickles, amethyst buds, big
dripleaf on clay), stone, glass, air and some water sources; the actions put water sources in,
take blocks out and put glass in, so that water flows past, into, out of and around the blocks.
"""
import json
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 40
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
os.makedirs(out, exist_ok=True)

STONE = "minecraft:stone"
GLASS = "minecraft:glass"
WATER = "minecraft:water[level=0]"
AIR = "minecraft:air"
CLAY = "minecraft:clay"

DUMP = {b["id"]: b for b in json.load(open(os.environ["MC_HOME"] + "/reports/blockdump.json"))["blocks"]}


def check(state):
    bid, _, rest = state.partition("[")
    b = DUMP[bid]
    props = [kv.split("=") for kv in rest.rstrip("]").split(",")] if rest else []
    want = sorted(p["name"] for p in b["properties"])
    if [k for k, _ in props] != want:
        sys.exit(f"{state}: properties must be {want}")
    for k, v in props:
        vals = next(p["values"] for p in b["properties"] if p["name"] == k)
        if v not in [str(x) for x in vals]:
            sys.exit(f"{state}: {k} must be one of {vals}")


def logged(rng):
    """A random waterlogged block that is not a full cube (waterlogged most of the time)."""
    w = "true" if rng.random() < 0.8 else "false"
    hz = ["north", "south", "west", "east"]
    six = hz + ["up", "down"]
    kind = rng.choice([
        "rod", "rod", "chain", "slab", "stairs", "trapdoor", "wall", "fence", "bars", "pane",
        "lantern", "candle", "pickle", "bud", "dripleaf",
    ])
    if kind == "rod":
        return f"minecraft:lightning_rod[facing={rng.choice(six)},powered=false,waterlogged={w}]"
    if kind == "chain":
        return f"minecraft:iron_chain[axis={rng.choice('xyz')},waterlogged={w}]"
    if kind == "slab":
        return f"minecraft:{rng.choice(['oak', 'stone'])}_slab[type={rng.choice(['top', 'bottom'])},waterlogged={w}]"
    if kind == "stairs":
        return (f"minecraft:oak_stairs[facing={rng.choice(hz)},half={rng.choice(['top', 'bottom'])},"
                f"shape=straight,waterlogged={w}]")
    if kind == "trapdoor":
        return (f"minecraft:iron_trapdoor[facing={rng.choice(hz)},half={rng.choice(['top', 'bottom'])},"
                f"open={rng.choice(['true', 'false'])},powered=false,waterlogged={w}]")
    if kind == "wall":
        side = lambda: rng.choice(["none", "low", "tall"])
        return (f"minecraft:cobblestone_wall[east={side()},north={side()},south={side()},"
                f"up={rng.choice(['true', 'false'])},waterlogged={w},west={side()}]")
    if kind in ("fence", "bars", "pane"):
        bid = {"fence": "oak_fence", "bars": "iron_bars", "pane": "glass_pane"}[kind]
        b = lambda: rng.choice(["true", "false"])
        return f"minecraft:{bid}[east={b()},north={b()},south={b()},waterlogged={w},west={b()}]"
    if kind == "lantern":
        return f"minecraft:lantern[hanging={rng.choice(['true', 'false'])},waterlogged={w}]"
    if kind == "candle":
        return f"minecraft:candle[candles={rng.randint(1, 4)},lit=false,waterlogged={w}]"
    if kind == "pickle":
        return f"minecraft:sea_pickle[pickles={rng.randint(1, 4)},waterlogged={w}]"
    if kind == "bud":
        bud = rng.choice(["small_amethyst_bud", "medium_amethyst_bud", "large_amethyst_bud",
                          "amethyst_cluster"])
        return f"minecraft:{bud}[facing={rng.choice(six)},waterlogged={w}]"
    return f"minecraft:big_dripleaf[facing={rng.choice(hz)},tilt=none,waterlogged={w}]"


N = 6  # the basin: x and z from 0 to N, the inside from 1 to N - 1
H = 4  # walls from y = 1 to y = H


def scenario(i, rng):
    fill = [
        {"min": [0, 0, 0], "max": [N, 0, N], "state": STONE},
        {"min": [0, 1, 0], "max": [N, H, 0], "state": STONE},
        {"min": [0, 1, N], "max": [N, H, N], "state": STONE},
        {"min": [0, 1, 0], "max": [0, H, N], "state": STONE},
        {"min": [N, 1, 0], "max": [N, H, N], "state": STONE},
    ]
    blocks = []
    inside = [(x, y, z) for x in range(1, N) for y in (1, 2) for z in range(1, N)]
    for (x, y, z) in inside:
        r = rng.random()
        if r < 0.40:
            continue
        if r < 0.75:
            st = logged(rng)
        elif r < 0.85:
            st = STONE
        elif r < 0.92:
            st = GLASS
        else:
            st = WATER
        if "big_dripleaf" in st:
            # the dripleaf stands on clay, in the floor or on the layer below
            if y == 1:
                blocks.append(([x, 0, z], CLAY))
            else:
                blocks = [b for b in blocks if b[0] != [x, 1, z]]
                blocks.append(([x, 1, z], CLAY))
        blocks.append(([x, y, z], st))
    actions = []
    for _ in range(rng.randint(2, 4)):
        x, z = rng.randint(1, N - 1), rng.randint(1, N - 1)
        actions.append({"tick": rng.randint(1, 30), "type": "set", "pos": [x, rng.choice([2, 3]), z],
                        "state": WATER, "flags": 3})
    for _ in range(rng.randint(1, 3)):
        x, y, z = rng.choice(inside)
        actions.append({"tick": rng.randint(10, 55), "type": "set", "pos": [x, y, z],
                        "state": rng.choice([AIR, AIR, GLASS]), "flags": 3})
    for f_ in fill:
        check(f_["state"])
    for _, st in blocks:
        check(st)
    for a in actions:
        check(a["state"])
    s = {
        "name": f"waterlogged-flow-{i:02d}",
        "ticks": 70,
        "box": {"min": [0, 0, 0], "max": [N, H + 1, N]},
        "fill": fill,
        "blocks": [{"pos": p, "state": st} for p, st in blocks],
        "actions": sorted(actions, key=lambda a: a["tick"]),
    }
    with open(os.path.join(out, s["name"] + ".json"), "w") as f:
        json.dump(s, f, indent=1)
        f.write("\n")


rng = random.Random(seed)
for i in range(count):
    scenario(i, rng)
