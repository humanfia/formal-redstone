#!/usr/bin/env python3
"""Writes the scenarios of the unit `growth` (conformance/data/FORMAT.md): plants that grow on random
ticks, dripstone, turtle eggs, and bone meal by hand and from a dispenser.

    conformance/data/palettes/plant_growth_gen.py conformance/data/scenarios/growth

The output is a function of this file and of blockdump.json (for the canonical block states).

How the scenarios are built:

* Everything stands in the chunk (0, 0) and, where it can, in the section from y = 0 to 15: a
  block gets a random tick with probability speed / 4096 per game tick, so the game rule
  `random_tick_speed` is set high enough for the plants to grow within the scenario.
* The box of a scenario is given explicitly, with the air the plants grow into.
* Water and lava sit in pockets of solid blocks, so that they do not flow, and sand lies on
  stone, so that it does not fall.
* A sapling of stage 1 would grow a tree and a turtle egg of the last stage would hatch, which
  the model does not follow (`Level.overflow`): those scenarios are kept dark, short or slow
  enough that it does not happen in the recording.
"""

import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "fuzz"))
import fuzz  # noqa: E402

BLOCKS = fuzz.Blocks(fuzz.default_blockdump())


def st(pattern):
    """The canonical state of a pattern in which every property left out has its default."""
    states = BLOCKS.expand(pattern if ":" in pattern else "minecraft:" + pattern)
    assert len(states) == 1, pattern
    return states[0]


BONE_MEAL = "minecraft:bone_meal"


class Scenario:
    def __init__(self, name, ticks, speed=0, lo=(0, 0, 0), hi=(15, 15, 15), **settings):
        self.name, self.ticks, self.lo, self.hi = name, ticks, lo, hi
        self.settings = dict(settings)
        if speed:
            self.settings["randomTickSpeed"] = speed
        self.blocks = {}
        self.nbt = {}
        self.actions = []

    def put(self, pos, state, nbt=None):
        pos = tuple(pos)
        assert all(self.lo[i] <= pos[i] <= self.hi[i] for i in range(3)), (self.name, pos)
        self.blocks[pos] = st(state)
        if nbt is not None:
            self.nbt[pos] = nbt

    def fill(self, lo, hi, state):
        for x in range(lo[0], hi[0] + 1):
            for y in range(lo[1], hi[1] + 1):
                for z in range(lo[2], hi[2] + 1):
                    self.put((x, y, z), state)

    def act(self, tick, kind, pos, **more):
        self.actions.append({"tick": tick, "type": kind, "pos": list(pos), **more})

    def bone_meal(self, tick, pos, face="up"):
        self.act(tick, "use_item", pos, face=face, item=BONE_MEAL)

    def json(self):
        # sand falls when it is updated: it gets stone below it, and the box reaches that far
        for p in sorted(self.blocks):
            below = (p[0], p[1] - 1, p[2])
            if self.blocks[p] in ("minecraft:sand", "minecraft:gravel") and below not in self.blocks:
                self.lo = (self.lo[0], min(self.lo[1], below[1]), self.lo[2])
                self.blocks[below] = st("stone")
        blocks = []
        for p in sorted(self.blocks):
            entry = {"pos": list(p), "state": self.blocks[p]}
            if p in self.nbt:
                entry["nbt"] = self.nbt[p]
            blocks.append(entry)
        out = {"name": self.name, "ticks": self.ticks,
               "box": {"min": list(self.lo), "max": list(self.hi)}}
        if self.settings:
            out["settings"] = self.settings
        out["blocks"] = blocks
        out["actions"] = sorted(self.actions, key=lambda a: a["tick"])
        return out


# The crops: block, number of ages.
CROPS = {"wheat": 8, "carrots": 8, "potatoes": 8, "beetroots": 4, "torchflower_crop": 2}


def crop_field(name, crop, speed, ticks, moisture=7, pattern="full", roof=None, water=False):
    """A 5 by 5 field of farmland with the crop at varying ages. `pattern` leaves places out:
    `rows` every other row, `sparse` every other place on both axes. `roof` puts a ceiling two
    blocks above the crops, of the given block (dark, or lit by glowstone)."""
    s = Scenario(name, ticks, speed, hi=(8, 4, 8))
    ages = CROPS[crop]
    s.fill((0, 0, 0), (8, 0, 8), "dirt")
    for x in range(1, 6):
        for z in range(1, 6):
            wet = moisture if (x + z) % 3 else max(moisture - 3, 0)
            s.put((x, 0, z), f"farmland[moisture={wet}]")
            if pattern == "rows" and z % 2 == 0:
                continue
            if pattern == "sparse" and (x % 2 == 0 or z % 2 == 0):
                continue
            if water and (x, z) == (3, 3):
                continue
            s.put((x, 1, z), f"{crop}[age={(x * 3 + z) % ages}]")
    if water:
        water_pocket(s, (3, 0, 3))
    if roof:
        s.fill((0, 3, 0), (8, 3, 8), "stone")
        for x, z in [(0, 0), (8, 8), (0, 8), (8, 0)]:
            s.fill((x, 1, z), (x, 2, z), "stone")
        for x in range(0, 9):
            for z in range(0, 9):
                if x in (0, 8) or z in (0, 8):
                    s.fill((x, 1, z), (x, 2, z), "stone")
        if roof == "lit":
            s.put((3, 3, 3), "glowstone")
            s.put((7, 3, 7), "glowstone")
    return s


def crops():
    out = []
    for crop in CROPS:
        short = crop.split("_")[0]
        out.append(crop_field(f"crop-{short}-wet", crop, 2000, 40))
        out.append(crop_field(f"crop-{short}-rows-dry", crop, 3000, 40, moisture=0, pattern="rows"))
    out.append(crop_field("crop-wheat-sparse-slow", "wheat", 300, 80, pattern="sparse"))
    out.append(crop_field("crop-wheat-water", "wheat", 1000, 60, water=True))
    out.append(crop_field("crop-carrots-dark", "carrots", 2000, 30, roof="dark"))
    out.append(crop_field("crop-potatoes-lit-room", "potatoes", 2000, 40, roof="lit"))
    out.append(crop_field("crop-beetroots-sparse", "beetroots", 3000, 40, moisture=2, pattern="sparse"))
    return out


def stems():
    out = []
    for stem in ["pumpkin_stem", "melon_stem"]:
        s = Scenario(f"stem-{stem.split('_')[0]}", 80, 3000, hi=(10, 3, 10))
        s.fill((0, 0, 0), (10, 0, 10), "dirt")
        for i, (x, z) in enumerate([(2, 2), (5, 2), (8, 2), (2, 5), (5, 5), (8, 5), (2, 8), (5, 8)]):
            s.put((x, 0, z), f"farmland[moisture={7 if i % 2 else 0}]")
            s.put((x, 1, z), f"{stem}[age={[7, 6, 5, 7, 3, 7, 0, 7][i]}]")
        # sides that take no fruit: stone below, a block in the way, farmland
        s.put((3, 0, 2), "stone")
        s.put((2, 1, 3), "stone")
        s.put((6, 0, 5), "farmland[moisture=7]")
        s.put((5, 0, 9), "stone")
        s.put((5, 0, 7), "stone")
        s.put((4, 0, 8), "stone")
        out.append(s)
    return out


def small_plants():
    out = []
    s = Scenario("pitcher-crop", 60, 3000, hi=(8, 4, 4))
    s.fill((0, 0, 0), (8, 0, 4), "farmland[moisture=7]")
    for x, age in [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 2), (7, 0)]:
        s.put((x, 1, 2), f"pitcher_crop[age={age},half=lower]")
        if age >= 3:
            s.put((x, 2, 2), f"pitcher_crop[age={age},half=upper]")
    s.put((6, 2, 2), "stone")  # in the way of the upper half
    out.append(s)

    s = Scenario("sweet-berry-bush", 40, 2000, hi=(8, 4, 4))
    s.fill((0, 0, 0), (8, 0, 4), "grass_block")
    for x in range(1, 8):
        s.put((x, 1, 1), f"sweet_berry_bush[age={x % 4}]")
        s.put((x, 1, 3), f"sweet_berry_bush[age={(x + 2) % 3}]")
    s.fill((3, 2, 1), (4, 2, 1), "stone")  # no light in the cell above these two
    out.append(s)

    s = Scenario("nether-wart", 40, 2000, hi=(8, 2, 4))
    s.fill((0, 0, 0), (8, 0, 4), "soul_sand")
    for x in range(1, 8):
        for z in range(1, 4):
            s.put((x, 1, z), f"nether_wart[age={(x + z) % 4}]")
    out.append(s)

    # Mushrooms spread in the dark, on solid blocks; on mycelium also under the sky.
    s = Scenario("mushroom-spread", 60, 3000, hi=(12, 4, 12))
    s.fill((0, 0, 0), (12, 0, 12), "stone")
    s.fill((0, 4, 0), (12, 4, 12), "stone")
    for x in range(13):
        for z in range(13):
            if x in (0, 12) or z in (0, 12):
                s.fill((x, 1, z), (x, 3, z), "stone")
    s.put((3, 1, 3), "brown_mushroom")
    s.put((9, 1, 9), "red_mushroom")
    s.put((6, 1, 6), "stone")
    s.put((6, 2, 6), "brown_mushroom")
    out.append(s)

    s = Scenario("mushroom-mycelium", 60, 2000, hi=(12, 3, 12))
    s.fill((0, 0, 0), (12, 0, 12), "mycelium")
    s.put((3, 1, 3), "red_mushroom")
    s.put((8, 1, 8), "brown_mushroom")
    s.put((8, 1, 9), "brown_mushroom")
    out.append(s)

    s = Scenario("mushroom-crowded", 40, 3000, hi=(8, 3, 8))
    s.fill((0, 0, 0), (8, 0, 8), "podzol")
    for x, z in [(2, 2), (3, 4), (5, 3), (4, 6), (6, 6)]:
        s.put((x, 1, z), "brown_mushroom")
    out.append(s)

    # Saplings in the dark draw nothing.
    s = Scenario("sapling-dark", 30, 2000, hi=(6, 3, 4))
    s.fill((0, 0, 0), (6, 0, 4), "dirt")
    s.fill((0, 3, 0), (6, 3, 4), "stone")
    for x in range(7):
        for z in range(5):
            if x in (0, 6) or z in (0, 4):
                s.fill((x, 1, z), (x, 2, z), "stone")
    for x, kind in [(1, "oak"), (2, "birch"), (3, "spruce"), (4, "cherry"), (5, "acacia")]:
        s.put((x, 1, 2), f"{kind}_sapling[stage={x % 2}]")
    out.append(s)

    # Saplings under the sky go from stage 0 to stage 1; slow and short, so no tree grows.
    s = Scenario("sapling-stage", 12, 400, hi=(8, 3, 4))
    s.fill((0, 0, 0), (8, 0, 4), "dirt")
    for x in range(1, 8):
        for z in range(1, 4):
            s.put((x, 1, z), f"{['oak', 'birch', 'jungle'][z - 1]}_sapling[stage=0]")
    out.append(s)

    s = Scenario("propagule-hanging", 30, 1500, hi=(8, 4, 2))
    s.fill((0, 4, 0), (8, 4, 2), "mangrove_leaves[persistent=true]")
    for x in range(1, 8):
        s.put((x, 3, 1), f"mangrove_propagule[age={x % 5},hanging=true]")
    out.append(s)

    s = Scenario("propagule-ground", 10, 300, hi=(8, 2, 2))
    s.fill((0, 0, 0), (8, 0, 2), "mud")
    for x in range(1, 8):
        s.put((x, 1, 1), "mangrove_propagule[age=4,hanging=false,stage=0]")
    out.append(s)
    return out


def water_pocket(s, pos):
    """A water source at `pos`, which must have solid blocks on its sides already, with stone
    below it; the box of the scenario is made to reach that far down."""
    s.lo = (s.lo[0], min(s.lo[1], pos[1] - 1), s.lo[2])
    s.put((pos[0], pos[1] - 1, pos[2]), "stone")
    s.put(pos, "water[level=0]")


def columns():
    out = []
    # Cactus: single and stacked, at the ages where something happens.
    s = Scenario("cactus-grow", 60, 3000, hi=(14, 5, 6))
    s.fill((0, 0, 0), (14, 0, 6), "sand")
    for i, age in enumerate([0, 7, 8, 14, 15, 8, 15]):
        s.put((1 + 2 * i, 1, 1), f"cactus[age={age}]")
    for i, age in enumerate([8, 15, 3, 15, 8, 14, 0]):
        x = 1 + 2 * i
        s.put((x, 1, 3), "cactus[age=5]")
        s.put((x, 2, 3), f"cactus[age={age}]")
    for i, age in enumerate([8, 15, 7, 8, 15, 8, 2]):
        x = 1 + 2 * i
        s.put((x, 1, 5), "cactus[age=15]")
        s.put((x, 2, 5), "cactus[age=9]")
        s.put((x, 3, 5), f"cactus[age={age}]")
    out.append(s)

    # A cactus farm: a block beside the place the cactus grows into breaks the new cactus.
    s = Scenario("cactus-farm", 120, 2500, hi=(8, 4, 4))
    s.fill((0, 0, 0), (8, 0, 4), "sand")
    for x in (1, 3, 5, 7):
        s.put((x, 1, 2), f"cactus[age={12 + x // 2}]")
        s.put((x + 1, 2, 2), "oak_fence" if x != 5 else "stone")
    out.append(s)

    # Sugar cane beside water.
    s = Scenario("sugar-cane-grow", 60, 3000, hi=(14, 5, 4))
    s.fill((0, 0, 0), (14, 0, 4), "sand")
    for x in range(1, 14, 2):
        water_pocket(s, (x, 0, 1))
    for i, age in enumerate([0, 14, 15, 7, 15, 13, 15]):
        x = 1 + 2 * i
        s.put((x, 1, 2), f"sugar_cane[age={age if i % 3 == 0 else 3}]")
        if i % 3:
            s.put((x, 2, 2), f"sugar_cane[age={age if i % 3 == 1 else 9}]")
        if i % 3 == 2:
            s.put((x, 3, 2), f"sugar_cane[age={age}]")
    s.put((3, 3, 2), "stone")  # no air above this one
    out.append(s)
    return out


def harvester(name, plant, ground, ticks, speed, drops=False):
    """The classic farm cell: the plant on its ground, a piston at the second block facing it,
    an observer above the piston that looks at the third block, and dust behind the observer
    on a block behind the piston."""
    settings = {"blockDrops": True} if drops else {}
    s = Scenario(name, ticks, speed, hi=(6, 5, 4), **settings)
    s.fill((0, 0, 0), (6, 0, 4), "stone")
    s.put((2, 0, 2), ground)
    if plant == "sugar_cane":
        water_pocket(s, (2, 0, 1))
        s.put((2, 1, 2), "sugar_cane[age=10]")
        s.put((2, 2, 2), "sugar_cane[age=14]")
    elif plant == "bamboo":
        s.put((2, 1, 2), "bamboo[age=0,leaves=small,stage=0]")
        s.put((2, 2, 2), "bamboo[age=0,leaves=large,stage=0]")
    s.put((3, 1, 2), "stone")
    s.put((3, 2, 2), "piston[extended=false,facing=west]")
    s.put((3, 3, 2), "observer[facing=west,powered=false]")
    s.put((4, 1, 2), "stone")
    s.put((4, 2, 2), "stone")
    s.put((4, 3, 2), "redstone_wire")
    return s


def harvesters():
    return [
        harvester("farm-sugar-cane", "sugar_cane", "sand", 200, 2000),
        harvester("farm-sugar-cane-fast", "sugar_cane", "dirt", 120, 4096),
        harvester("farm-bamboo", "bamboo", "dirt", 150, 2000),
        # the same cells with drops: the harvest lies around as items
        harvester("farm-sugar-cane-drops", "sugar_cane", "sand", 160, 2500, drops=True),
        harvester("farm-bamboo-drops", "bamboo", "dirt", 100, 2500, drops=True),
    ]


def two_chunks():
    """Wheat on both sides of a chunk border: the two chunks tick one after the other."""
    s = Scenario("crop-wheat-two-chunks", 40, 2000, lo=(10, 0, 10), hi=(21, 2, 21))
    s.fill((10, 0, 10), (21, 0, 21), "farmland[moisture=7]")
    for x in range(11, 21):
        for z in range(11, 21):
            if (x + z) % 2:
                s.put((x, 1, z), f"wheat[age={(x * 5 + z) % 8}]")
    return [s]


def bamboo():
    out = []
    s = Scenario("bamboo-grow", 60, 3000, hi=(14, 17, 4))
    s.fill((0, 0, 0), (14, 0, 4), "dirt")
    s.put((1, 1, 2), "bamboo_sapling")
    s.put((3, 1, 2), "bamboo_sapling")
    s.put((3, 3, 2), "stone")
    for x, height in [(5, 1), (7, 2), (9, 3), (11, 5), (13, 11)]:
        for y in range(1, height + 1):
            top = y == height
            leaves = "large" if top and height > 2 else "small" if y >= height - 1 and height > 1 else "none"
            s.put((x, y, 2), f"bamboo[age={1 if height > 3 else 0},leaves={leaves},stage=0]")
    # a sapling under a block has no light above it
    s.put((1, 1, 0), "bamboo_sapling")
    s.put((1, 2, 0), "stone")
    out.append(s)

    s = Scenario("bamboo-tall", 80, 4096, hi=(4, 17, 4))
    s.fill((0, 0, 0), (4, 0, 4), "dirt")
    for x, z, height in [(1, 1, 10), (3, 1, 12), (1, 3, 14), (3, 3, 13)]:
        for y in range(1, height + 1):
            leaves = "large" if y == height else "small" if y == height - 1 else "none"
            s.put((x, y, z), f"bamboo[age=1,leaves={leaves},stage=0]")
    out.append(s)
    return out


def growing_plants():
    out = []
    # Kelp in a tank of glass.
    s = Scenario("kelp-grow", 60, 3000, hi=(10, 8, 2))
    s.fill((0, 0, 0), (10, 0, 2), "stone")
    s.fill((0, 1, 0), (10, 7, 2), "glass")
    for i, x in enumerate(range(1, 10, 2)):
        s.fill((x, 1, 1), (x, 7, 1), "water[level=0]")
        s.put((x, 1, 1), f"kelp[age={[0, 10, 24, 25, 3][i]}]" if i != 1 else "kelp_plant")
        if i == 1:
            s.put((x, 2, 1), "kelp_plant")
            s.put((x, 3, 1), "kelp[age=20]")
        if i == 4:
            s.put((x, 3, 1), "stone")
    out.append(s)

    s = Scenario("cave-vines-grow", 60, 3000, hi=(10, 10, 2))
    s.fill((0, 10, 0), (10, 10, 2), "stone")
    for i, x in enumerate(range(1, 10, 2)):
        age = [0, 12, 24, 25, 5][i]
        if i == 1:
            s.put((x, 9, 1), "cave_vines_plant[berries=true]")
            s.put((x, 8, 1), "cave_vines_plant[berries=false]")
            s.put((x, 7, 1), f"cave_vines[age={age},berries=false]")
        else:
            s.put((x, 9, 1), f"cave_vines[age={age},berries={'true' if i == 2 else 'false'}]")
        if i == 4:
            s.put((x, 6, 1), "stone")
    out.append(s)

    s = Scenario("nether-vines-grow", 60, 3000, hi=(10, 12, 4))
    s.fill((0, 0, 0), (10, 0, 4), "netherrack")
    s.fill((0, 12, 0), (10, 12, 4), "netherrack")
    for i, x in enumerate(range(1, 10, 2)):
        age = [0, 12, 24, 25, 5][i]
        s.put((x, 1, 1), f"twisting_vines[age={age}]")
        s.put((x, 11, 3), f"weeping_vines[age={age}]")
    out.append(s)

    # Chorus flowers on end stone.
    for name, speed, ticks in [("chorus-grow", 2500, 100), ("chorus-grow-fast", 4096, 60)]:
        s = Scenario(name, ticks, speed, lo=(0, 0, 0), hi=(15, 40, 15))
        s.fill((4, 0, 4), (12, 0, 12), "end_stone")
        s.put((8, 1, 8), "chorus_flower[age=0]")
        if "fast" in name:
            s.put((5, 1, 5), "chorus_plant[down=true,up=true]")
            s.put((5, 2, 5), "chorus_plant[down=true,up=true]")
            s.put((5, 3, 5), "chorus_flower[age=2]")
            s.put((11, 1, 11), "chorus_flower[age=4]")
            s.put((11, 1, 5), "chorus_flower[age=5]")
        out.append(s)
    return out


def vines():
    out = []
    s = Scenario("vine-spread", 80, 2500, hi=(15, 12, 15))
    s.fill((0, 0, 0), (15, 0, 15), "stone")
    s.fill((4, 1, 8), (11, 9, 8), "stone")  # a wall
    s.put((7, 6, 7), "vine[south=true]")
    s.put((9, 4, 9), "vine[north=true]")
    s.fill((2, 8, 2), (5, 8, 5), "stone")  # a ceiling
    s.put((3, 7, 3), "vine[up=true]")
    s.put((12, 1, 3), "stone")
    s.put((12, 2, 3), "stone")
    s.put((13, 2, 3), "vine[west=true]")
    out.append(s)

    s = Scenario("vine-corner", 80, 3000, hi=(12, 8, 12))
    s.fill((0, 0, 0), (12, 0, 12), "stone")
    s.fill((5, 1, 5), (7, 6, 7), "stone")  # a pillar
    s.put((4, 4, 6), "vine[east=true]")
    s.put((6, 3, 8), "vine[north=true]")
    s.put((8, 5, 5), "vine[west=true]")
    s.put((8, 4, 5), "vine[west=true]")
    out.append(s)
    return out


def leaves():
    s = Scenario("leaves-decay", 80, 2500, hi=(8, 8, 8))
    s.fill((0, 0, 0), (8, 0, 8), "dirt")
    s.fill((4, 1, 4), (4, 4, 4), "oak_log")
    for x in range(2, 7):
        for y in range(3, 6):
            for z in range(2, 7):
                if (x, y, z) not in s.blocks and abs(x - 4) + abs(z - 4) + abs(y - 4) <= 3:
                    d = abs(x - 4) + abs(z - 4) + max(0, y - 4)
                    s.put((x, y, z), f"oak_leaves[distance={max(1, min(d, 7))},persistent={'true' if (x, z) == (2, 4) else 'false'}]")
    for y in range(4, 0, -1):
        s.act(2, "destroy", (4, y, 4))
    return [s]


def dripstone():
    out = []

    def stalactite(s, x, z, top, length, above, merged=None):
        """A stalactite of `length` blocks under a dripstone block at `top`, with `above` in
        a pocket over it."""
        s.put((x, top, z), "dripstone_block")
        for dx, dz in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            s.put((x + dx, top + 1, z + dz), "stone")
        s.put((x, top + 1, z), above)
        for i in range(length):
            y = top - 1 - i
            if i == length - 1:
                thickness = "tip"
            elif i == length - 2:
                thickness = "frustum"
            elif i == 0:
                thickness = "base"
            else:
                thickness = "middle"
            s.put((x, y, z), f"pointed_dripstone[thickness={thickness},vertical_direction=down]")

    s = Scenario("dripstone-grow", 250, 3000, hi=(15, 15, 6))
    s.fill((0, 0, 0), (15, 0, 6), "stone")
    for i, x in enumerate(range(2, 15, 3)):
        stalactite(s, x, 3, 12, [1, 2, 3, 1, 6][i], "water[level=0]")
        if i == 1:
            s.fill((x, 1, 3), (x, 4, 3), "stone")
        if i == 3:
            s.put((x, 1, 3), "pointed_dripstone[thickness=tip,vertical_direction=up]")
    out.append(s)

    s = Scenario("dripstone-merge", 250, 3500, hi=(12, 15, 6))
    s.fill((0, 0, 0), (12, 0, 6), "stone")
    for i, x in enumerate(range(2, 12, 3)):
        stalactite(s, x, 3, 6, 2, "water[level=0]")
        s.put((x, 1, 3), "pointed_dripstone[thickness=frustum,vertical_direction=up]")
        s.put((x, 2, 3), "pointed_dripstone[thickness=tip,vertical_direction=up]")
    out.append(s)

    s = Scenario("dripstone-cauldron", 200, 1500, hi=(15, 15, 6))
    s.fill((0, 0, 0), (15, 0, 6), "stone")
    kinds = ["water[level=0]", "lava[level=0]", "mud", "water[level=0]", "lava[level=0]"]
    for i, x in enumerate(range(2, 15, 3)):
        stalactite(s, x, 3, 10, [1, 1, 2, 3, 2][i], kinds[i])
        cauldron = ["cauldron", "cauldron", "cauldron", "water_cauldron[level=2]", "cauldron"][i]
        s.put((x, 1 + (i % 2) * 2, 3), cauldron)
        if i % 2:
            s.fill((x, 1, 3), (x, 2, 3), "stone")
    out.append(s)

    s = Scenario("dripstone-cauldron-fast", 150, 4096, hi=(12, 12, 6))
    s.fill((0, 0, 0), (12, 0, 6), "stone")
    kinds = ["water[level=0]", "lava[level=0]", "water[level=0]", "lava[level=0]"]
    for i, x in enumerate(range(2, 12, 3)):
        stalactite(s, x, 3, 8, 1 + i % 2, kinds[i])
        s.put((x, 1, 3), ["cauldron", "cauldron", "powder_snow_cauldron[level=1]", "lava_cauldron"][i])
        if i == 3:
            s.put((x, 4, 3), "oak_fence")  # a drop does not pass the post of a fence
    out.append(s)

    s = Scenario("dripstone-mud", 100, 3000, hi=(9, 12, 6))
    s.fill((0, 0, 0), (9, 0, 6), "stone")
    for i, x in enumerate(range(2, 9, 3)):
        stalactite(s, x, 3, 8, 1 + i, "mud")
        s.put((x, 1, 3), "cauldron")
    out.append(s)

    s = Scenario("sulfur-spike-grow", 200, 4096, hi=(9, 12, 6))
    s.fill((0, 0, 0), (9, 0, 6), "stone")
    for i, x in enumerate(range(2, 9, 3)):
        s.put((x, 8, 3), "sulfur")
        s.put((x, 7, 3), "sulfur_spike[thickness=tip,vertical_direction=down]")
        if i == 1:
            s.put((x, 1, 3), "sulfur_spike[thickness=tip,vertical_direction=up]")
    out.append(s)
    return out


def turtle_eggs():
    out = []
    # Not on sand: the egg only draws.
    for name, day in [("turtle-egg-stone-night", 21500), ("turtle-egg-stone-day", 6000)]:
        s = Scenario(name, 30, 2000, hi=(8, 2, 4), dayTime=day)
        s.fill((0, 0, 0), (8, 0, 4), "stone")
        for x in range(1, 8):
            s.put((x, 1, 2), f"turtle_egg[eggs={1 + x % 4},hatch={x % 3}]")
        out.append(s)
    # On sand by day the chance is one in five hundred.
    s = Scenario("turtle-egg-sand-day", 40, 4096, hi=(12, 2, 6), dayTime=6000)
    s.fill((0, 0, 0), (12, 0, 6), "sand")
    for x in range(1, 12):
        for z in range(1, 6):
            s.put((x, 1, z), f"turtle_egg[eggs={1 + (x + z) % 4},hatch=0]")
    out.append(s)
    # On sand in the hatching hour every random tick cracks the egg; short and slow.
    s = Scenario("turtle-egg-sand-night", 6, 150, hi=(12, 2, 6), dayTime=21500)
    s.fill((0, 0, 0), (12, 0, 6), "sand")
    for x in range(1, 12):
        for z in range(1, 6):
            s.put((x, 1, z), f"turtle_egg[eggs={1 + (x + z) % 4},hatch=0]")
    out.append(s)
    return out


def bone_meal_by_hand():
    out = []
    s = Scenario("bonemeal-crops", 12, hi=(12, 3, 4))
    s.fill((0, 0, 0), (12, 0, 4), "farmland[moisture=7]")
    targets = [(1, "wheat[age=0]"), (2, "wheat[age=6]"), (3, "wheat[age=7]"), (4, "carrots[age=2]"),
               (5, "potatoes[age=5]"), (6, "beetroots[age=0]"), (7, "beetroots[age=3]"),
               (8, "torchflower_crop[age=0]"), (9, "torchflower_crop[age=1]"),
               (10, "pumpkin_stem[age=1]"), (11, "melon_stem[age=6]")]
    for x, state in targets:
        s.put((x, 1, 2), state)
    for t in (1, 3, 5, 7, 9):
        for x, _ in targets:
            s.bone_meal(t, (x, 1, 2))
    out.append(s)

    s = Scenario("bonemeal-stem-fruit", 12, hi=(8, 3, 4))
    s.fill((0, 0, 0), (8, 0, 4), "dirt")
    for x in (2, 5):
        s.put((x, 0, 2), "farmland[moisture=7]")
        s.put((x, 1, 2), f"{'pumpkin' if x == 2 else 'melon'}_stem[age=5]")
    for t in range(1, 11):
        s.bone_meal(t, (2, 1, 2))
        s.bone_meal(t, (5, 1, 2), face="north")
    out.append(s)

    s = Scenario("bonemeal-plants", 12, hi=(14, 4, 4))
    s.fill((0, 0, 0), (14, 0, 4), "grass_block")
    s.put((1, 1, 2), "sweet_berry_bush[age=0]")
    s.put((2, 1, 2), "sweet_berry_bush[age=2]")
    s.put((3, 1, 2), "short_grass")
    s.put((4, 1, 2), "fern")
    s.put((5, 1, 2), "fern")
    s.put((5, 2, 2), "stone")
    s.put((6, 1, 2), "rose_bush[half=lower]")
    s.put((6, 2, 2), "rose_bush[half=upper]")
    s.put((7, 1, 2), "pink_petals[flower_amount=1]")
    s.put((8, 1, 2), "wildflowers[flower_amount=3]")
    s.put((9, 0, 2), "farmland[moisture=7]")
    s.put((9, 1, 2), "pitcher_crop[age=0,half=lower]")
    s.put((10, 0, 2), "farmland[moisture=7]")
    s.put((10, 1, 2), "pitcher_crop[age=3,half=lower]")
    s.put((10, 2, 2), "pitcher_crop[age=3,half=upper]")
    s.put((11, 0, 2), "sand")
    s.put((11, 1, 2), "short_dry_grass")
    s.put((12, 1, 2), "tall_grass[half=lower]")
    s.put((12, 2, 2), "tall_grass[half=upper]")
    for t in (1, 3, 5, 7, 9):
        for x in range(1, 13):
            # tall dry grass spreads to a shuffled side and a ripe berry bush is picked:
            # the model follows neither
            if (x == 11 and t > 1) or (x == 2 and t > 1) or (x == 1 and t > 5):
                continue
            s.bone_meal(t, (x, 1, 2), face="north" if x % 2 else "up")
        s.bone_meal(t + 1, (10, 2, 2), face="south")
    out.append(s)

    s = Scenario("bonemeal-columns", 12, hi=(12, 12, 4))
    s.fill((0, 0, 0), (12, 0, 4), "dirt")
    s.put((1, 1, 2), "bamboo_sapling")
    for y in (1, 2, 3):
        s.put((3, y, 2), f"bamboo[age=0,leaves={'none' if y == 1 else 'small' if y == 2 else 'large'},stage=0]")
    s.put((5, 1, 2), "bamboo[age=0,leaves=small,stage=1]")
    s.put((7, 1, 2), "bamboo[age=1,leaves=small,stage=0]")
    s.put((7, 3, 2), "stone")
    s.fill((9, 12, 0), (12, 12, 4), "stone")
    s.put((9, 11, 2), "cave_vines[age=3,berries=false]")
    s.put((10, 11, 2), "cave_vines_plant[berries=false]")
    s.put((10, 10, 2), "cave_vines[age=25,berries=true]")
    s.put((11, 11, 2), "pale_hanging_moss[tip=false]")
    s.put((11, 10, 2), "pale_hanging_moss[tip=true]")
    for t in (1, 3, 5, 7, 9):
        s.bone_meal(t, (1, 1, 2), face="north")
        s.bone_meal(t, (3, 1 + (t // 2) % 3, 2), face="north")
        s.bone_meal(t, (5, 1, 2), face="north")
        s.bone_meal(t, (7, 1, 2), face="north")
        s.bone_meal(t, (9, 11, 2), face="north")
        s.bone_meal(t, (10, 11 - (t // 2) % 2, 2), face="north")
        s.bone_meal(t, (11, 11, 2), face="north")
    out.append(s)

    s = Scenario("bonemeal-nether-vines", 14, hi=(8, 30, 4))
    s.fill((0, 0, 0), (8, 0, 4), "netherrack")
    s.fill((0, 30, 0), (8, 30, 4), "netherrack")
    s.put((1, 1, 2), "twisting_vines[age=0]")
    s.put((3, 1, 2), "twisting_vines_plant")
    s.put((3, 2, 2), "twisting_vines[age=20]")
    s.put((5, 29, 2), "weeping_vines[age=24]")
    s.put((7, 29, 2), "weeping_vines_plant")
    s.put((7, 28, 2), "weeping_vines[age=5]")
    s.put((7, 20, 2), "stone")
    for t in (1, 4, 7, 10):
        s.bone_meal(t, (1, 1, 2), face="north")
        s.bone_meal(t + 1, (3, 1, 2), face="north")
        s.bone_meal(t + 1, (5, 29, 2), face="north")
        s.bone_meal(t + 2, (7, 29, 2), face="north")
    out.append(s)

    s = Scenario("bonemeal-kelp", 12, hi=(8, 9, 2))
    s.fill((0, 0, 0), (8, 0, 2), "stone")
    s.fill((0, 1, 0), (8, 8, 2), "glass")
    for x in (1, 3, 5, 7):
        s.fill((x, 1, 1), (x, 8 if x != 5 else 3, 1), "water[level=0]")
    s.put((1, 1, 1), "kelp[age=0]")
    s.put((3, 1, 1), "kelp_plant")
    s.put((3, 2, 1), "kelp[age=24]")
    s.put((5, 1, 1), "kelp_plant")
    s.put((5, 2, 1), "kelp_plant")
    s.put((5, 3, 1), "kelp[age=7]")
    s.put((7, 1, 1), "seagrass")
    for t in (1, 3, 5, 7, 9):
        s.bone_meal(t, (1, 1, 1))
        s.bone_meal(t, (3, 1, 1))
        s.bone_meal(t, (5, 1, 1))
    s.bone_meal(4, (7, 1, 1))
    s.bone_meal(8, (7, 1, 1))
    out.append(s)

    s = Scenario("bonemeal-attached", 12, hi=(8, 6, 4))
    s.fill((0, 0, 0), (8, 0, 4), "stone")
    s.fill((1, 1, 2), (1, 3, 2), "jungle_log")
    s.put((1, 2, 1), "cocoa[age=0,facing=south]")
    s.put((2, 2, 2), "cocoa[age=1,facing=west]")
    s.put((1, 3, 3), "cocoa[age=2,facing=north]")
    s.put((4, 3, 2), "rooted_dirt")
    s.put((6, 3, 2), "rooted_dirt")
    s.put((6, 2, 2), "stone")
    s.put((4, 5, 2), "mangrove_leaves[persistent=true]")
    s.put((6, 5, 2), "mangrove_leaves[persistent=true]")
    s.put((7, 3, 2), "mangrove_leaves[persistent=true]")
    s.put((7, 2, 2), "mangrove_propagule[age=1,hanging=true]")
    for t in (1, 3, 5, 7):
        s.bone_meal(t, (1, 2, 1), face="north")
        s.bone_meal(t, (2, 2, 2), face="east")
        s.bone_meal(t, (1, 3, 3), face="south")
        s.bone_meal(t, (4, 3, 2), face="north")
        s.bone_meal(t, (6, 3, 2), face="north")
        s.bone_meal(t + 1, (4, 5, 2), face="north")
        s.bone_meal(t + 1, (6, 5, 2), face="north")
        s.bone_meal(t + 1, (7, 2, 2), face="north")
    out.append(s)

    # A sculk sensor hears the player use the bone meal.
    s = Scenario("bonemeal-sensor", 30, hi=(8, 3, 4))
    s.fill((0, 0, 0), (8, 0, 4), "farmland[moisture=7]")
    s.put((2, 1, 2), "wheat[age=0]")
    s.put((6, 1, 2), "wheat[age=7]")
    s.put((4, 1, 2), "sculk_sensor")
    s.bone_meal(2, (2, 1, 2))
    s.bone_meal(4, (6, 1, 2))
    s.bone_meal(20, (2, 1, 2), face="north")
    out.append(s)

    # Bone meal on the sturdy side of a block that cannot take it, next to water: seagrass.
    s = Scenario("bonemeal-water-plant", 12, hi=(9, 3, 6))
    s.fill((0, 0, 0), (9, 0, 6), "stone")
    s.fill((3, 1, 0), (9, 1, 6), "stone")
    for x in range(4, 9):
        for z in range(1, 6):
            s.put((x, 1, z), "water[level=0]")
    s.put((3, 1, 3), "rooted_dirt")
    s.put((3, 1, 2), "grass_block")
    s.put((3, 2, 2), "stone")
    s.bone_meal(2, (3, 1, 3), face="east")
    s.bone_meal(5, (3, 1, 2), face="east")
    s.bone_meal(8, (3, 1, 3), face="up")
    out.append(s)

    # A standing propagule takes its second stage with a chance; a shelf mushroom grows.
    s = Scenario("bonemeal-misc", 6, hi=(10, 3, 4))
    s.fill((0, 0, 0), (10, 0, 4), "mud")
    for x in range(1, 7):
        s.put((x, 1, 2), "mangrove_propagule[age=4,hanging=false,stage=0]")
        s.bone_meal(2, (x, 1, 2), face="north")
    s.fill((8, 1, 3), (9, 2, 3), "stone")
    s.put((8, 1, 2), "shelf_mushroom[age=0,facing=north]")
    s.put((9, 2, 2), "shelf_mushroom[age=1,facing=north]")
    for t in (1, 3):
        s.bone_meal(t, (8, 1, 2), face="north")
        s.bone_meal(t, (9, 2, 2), face="north")
    out.append(s)

    # Bone meal on what takes none.
    s = Scenario("bonemeal-nothing", 6, hi=(8, 3, 4))
    s.fill((0, 0, 0), (8, 0, 4), "dirt")
    s.put((1, 1, 2), "stone")
    s.put((2, 1, 2), "dandelion")
    s.put((3, 1, 2), "sugar_cane[age=0]")
    water_pocket(s, (3, 0, 1))
    s.put((4, 1, 2), "cactus[age=0]")
    s.put((4, 0, 2), "sand")
    s.put((5, 1, 2), "nether_wart[age=0]")
    s.put((5, 0, 2), "soul_sand")
    s.put((6, 1, 2), "lever[face=floor,facing=north,powered=false]")
    for t in (1, 3):
        for x in range(1, 7):
            s.bone_meal(t, (x, 1, 2), face="south")
    out.append(s)
    return out


def dispenser(name, ticks, uses, build, count=16, **settings):
    """A dispenser at (3, 2, 3) facing east with bone meal, and a lever to trigger it; `build`
    puts the target at (4, 2, 3) and around."""
    s = Scenario(name, ticks, hi=(9, 12, 6), **settings)
    s.fill((0, 0, 0), (9, 0, 6), "stone")
    s.put((3, 1, 3), "stone")
    s.put((3, 2, 3), "dispenser[facing=east,triggered=false]",
          nbt='{Items:[{Slot:0b,id:"minecraft:bone_meal",count:%d}]}' % count)
    s.put((1, 2, 3), "stone")
    s.put((2, 2, 3), "lever[face=wall,facing=east,powered=false]")
    build(s)
    for i in range(uses):
        s.act(1 + 7 * i, "use", (2, 2, 3), face="up")
        s.act(4 + 7 * i, "use", (2, 2, 3), face="up")
    return s


def dispensers():
    def wheat(s):
        s.put((4, 1, 3), "farmland[moisture=7]")
        s.put((4, 2, 3), "wheat[age=0]")

    def stem(s):
        s.fill((4, 1, 2), (5, 1, 4), "dirt")
        s.put((4, 1, 3), "farmland[moisture=7]")
        s.put((4, 2, 3), "melon_stem[age=3]")

    def sapling(s):
        s.put((4, 1, 3), "dirt")
        s.put((4, 2, 3), "bamboo_sapling")

    def pool(s):
        # a basin of water, two deep, with a floor of sand and gravel
        s.fill((4, 1, 0), (9, 2, 6), "stone")
        for x in range(4, 9):
            for z in range(1, 6):
                s.put((x, 1, z), "sand" if (x + z) % 3 else "gravel")
                s.put((x, 2, z), "water[level=0]")
        s.put((6, 2, 4), "stone")
        for z in range(7):
            if z != 3:
                s.fill((3, 1, z), (3, 2, z), "stone")

    def deep_pool(s):
        s.fill((4, 0, 0), (9, 2, 6), "stone")
        for x in range(4, 9):
            for z in range(1, 6):
                s.put((x, 0, z), "dirt")
                s.fill((x, 1, z), (x, 2, z), "water[level=0]")
        for z in range(7):
            if z != 3:
                s.fill((3, 1, z), (3, 2, z), "stone")

    def cocoa(s):
        s.fill((5, 1, 3), (5, 3, 3), "jungle_log")
        s.put((4, 2, 3), "cocoa[age=0,facing=east]")

    def nothing(s):
        s.put((4, 2, 3), "stone")

    def flower(s):
        s.put((4, 1, 3), "grass_block")
        s.put((4, 2, 3), "sunflower[half=lower]")
        s.put((4, 3, 3), "sunflower[half=upper]")

    return [
        dispenser("dispenser-bonemeal-wheat", 30, 4, wheat),
        dispenser("dispenser-bonemeal-stem", 44, 6, stem),
        dispenser("dispenser-bonemeal-bamboo", 30, 4, sapling),
        dispenser("dispenser-bonemeal-pool", 30, 4, pool),
        dispenser("dispenser-bonemeal-deep-pool", 30, 4, deep_pool),
        dispenser("dispenser-bonemeal-cocoa", 30, 4, cocoa),
        dispenser("dispenser-bonemeal-stone", 16, 2, nothing),
        dispenser("dispenser-bonemeal-flower", 16, 2, flower),
        dispenser("dispenser-bonemeal-last-item", 16, 2, wheat, count=1),
    ]


def main():
    out = sys.argv[1]
    scenarios = (crops() + two_chunks() + stems() + small_plants() + columns() + harvesters()
                 + bamboo()
                 + growing_plants() + vines() + leaves() + dripstone() + turtle_eggs()
                 + bone_meal_by_hand() + dispensers())
    names = [s.name for s in scenarios]
    assert len(names) == len(set(names)), "duplicate names"
    os.makedirs(out, exist_ok=True)
    for s in scenarios:
        with open(os.path.join(out, s.name + ".json"), "w") as f:
            json.dump(s.json(), f, indent=1)
            f.write("\n")
    print(f"{len(scenarios)} scenarios in {out}")


if __name__ == "__main__":
    main()
