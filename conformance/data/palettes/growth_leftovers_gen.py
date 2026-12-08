#!/usr/bin/env python3
"""Scenarios for the growth that is not world generation: bone meal on small and big dripleaf,
sea pickles, bushes and tall dry grass, glow lichen and the pale moss carpet, by hand and from a
dispenser, and eyeblossoms (planted and potted) that follow the time of day on random ticks.

    conformance/data/palettes/growth_leftovers_gen.py conformance/data/scenarios

Writes `growth-leftovers/*` under the given directory.
"""
import json, os, sys

root = sys.argv[1]
UNIT = "growth-leftovers"
S = "minecraft:"


def emit(name, ticks, box, fill, blocks, actions, settings=None):
    sc = {"name": name, "ticks": ticks, "box": {"min": box[0], "max": box[1]}}
    if settings:
        sc["settings"] = settings
    sc["fill"] = fill
    sc["blocks"] = blocks
    sc["actions"] = sorted(actions, key=lambda a: a["tick"])
    os.makedirs(os.path.join(root, UNIT), exist_ok=True)
    with open(os.path.join(root, UNIT, name + ".json"), "w") as f:
        f.write("{\n")
        keys = list(sc)
        for i, k in enumerate(keys):
            v = sc[k]
            end = ",\n" if i + 1 < len(keys) else "\n"
            if isinstance(v, list) and v:
                rows = ",\n".join("    " + json.dumps(x) for x in v)
                f.write(f"  {json.dumps(k)}: [\n{rows}\n  ]{end}")
            else:
                f.write(f"  {json.dumps(k)}: {json.dumps(v)}{end}")
        f.write("}\n")


def B(pos, state, nbt=None):
    b = {"pos": list(pos), "state": state if state.startswith(S) else S + state}
    if nbt:
        b["nbt"] = nbt
    return b


def F(lo, hi, state):
    return {"min": list(lo), "max": list(hi), "state": S + state}


def meal(tick, pos, face="up"):
    return {"tick": tick, "type": "use_item", "pos": list(pos), "face": face,
            "item": S + "bone_meal"}


def small(facing, half, logged=False):
    return f"small_dripleaf[facing={facing},half={half},waterlogged={str(logged).lower()}]"


def big(facing, logged=False):
    return f"big_dripleaf[facing={facing},tilt=none,waterlogged={str(logged).lower()}]"


def stem(facing, logged=False):
    return f"big_dripleaf_stem[facing={facing},waterlogged={str(logged).lower()}]"


def lichen(logged=False, **faces):
    props = {d: faces.get(d, False) for d in ["down", "east", "north", "south", "up", "west"]}
    props["waterlogged"] = logged
    return "glow_lichen[" + ",".join(f"{k}={str(props[k]).lower()}" for k in sorted(props)) + "]"


def carpet(bottom=True, east="none", north="none", south="none", west="none"):
    return (f"pale_moss_carpet[bottom={str(bottom).lower()},east={east},north={north},"
            f"south={south},west={west}]")


def glass_column(x, z, y0, y1):
    """Glass on the four sides of the column (x, y0..y1, z) and on top of it."""
    out = []
    for y in range(y0, y1 + 1):
        for dx, dz in [(-1, 0), (1, 0), (0, -1), (0, 1)]:
            out.append(B((x + dx, y, z + dz), "glass"))
    out.append(B((x, y1 + 1, z), "glass"))
    return out


# ---------------------------------------------------------------------------------------------
# Small dripleaf: bone meal turns it into a big dripleaf of random height

def small_dripleaf(name, settings=None):
    fill = [F((0, 0, 0), (12, 0, 6), "clay")]
    blocks, actions = [], []
    # free columns, a low ceiling, a lower half alone, a click on the upper half
    cols = [(1, "north", None, "lower"), (3, "east", 4, "lower"), (5, "south", None, "upper"),
            (7, "west", 3, "lower"), (9, "north", 5, "upper")]
    for x, facing, ceiling, click in cols:
        blocks += [B((x, 1, 1), small(facing, "lower")), B((x, 2, 1), small(facing, "upper"))]
        if ceiling:
            blocks.append(B((x, ceiling, 1), "stone"))
        actions.append(meal(1, (x, 1 if click == "lower" else 2, 1)))
        # bone meal on the stem at the bottom grows the big dripleaf by one block
        actions.append(meal(6, (x, 1, 1)))
        actions.append(meal(9, (x, 2, 1)))
    blocks.append(B((11, 1, 1), small("east", "lower")))
    actions.append(meal(2, (11, 1, 1)))
    # a waterlogged plant in a glass column of water
    x, z = 2, 4
    blocks += glass_column(x, z, 1, 6)
    blocks += [B((x, 1, z), small("north", "lower", True)), B((x, 2, z), small("north", "upper", True))]
    blocks += [B((x, y, z), "water[level=0]") for y in range(3, 7)]
    actions.append(meal(3, (x, 1, z)))
    actions.append(meal(8, (x, 1, z)))
    # a small dripleaf under water on moss, with its upper half dry above the water
    x, z = 7, 4
    blocks += glass_column(x, z, 1, 1)[:-1]
    blocks += [B((x, 0, z), "moss_block"), B((x, 1, z), small("south", "lower", True)),
               B((x, 2, z), small("south", "upper"))]
    actions.append(meal(4, (x, 2, z)))
    emit(name, 14, ((0, 0, 0), (12, 8, 6)), fill, blocks, actions, settings)


# ---------------------------------------------------------------------------------------------
# Big dripleaf: bone meal on the leaf or a stem adds one block

def big_dripleaf(name, settings=None):
    fill = [F((0, 0, 0), (10, 0, 6), "clay")]
    blocks, actions = [], []
    blocks.append(B((1, 1, 1), big("north")))
    actions += [meal(1, (1, 1, 1)), meal(3, (1, 2, 1)), meal(5, (1, 1, 1))]
    blocks += [B((3, 1, 1), stem("east")), B((3, 2, 1), stem("east")), B((3, 3, 1), big("west"))]
    actions += [meal(1, (3, 1, 1)), meal(3, (3, 4, 1)), meal(5, (3, 2, 1))]
    blocks += [B((5, 1, 1), big("south")), B((5, 2, 1), "stone")]
    actions.append(meal(2, (5, 1, 1)))
    blocks += [B((7, 1, 1), big("north")), B((7, 3, 1), "stone")]
    actions += [meal(2, (7, 1, 1)), meal(4, (7, 1, 1))]
    # a stem with no leaf on top: not a valid target
    blocks += [B((9, 1, 1), stem("north")), B((9, 2, 1), "stone")]
    actions.append(meal(2, (9, 1, 1)))
    # waterlogged, in a glass column of water
    x, z = 2, 4
    blocks += glass_column(x, z, 1, 5)
    blocks.append(B((x, 1, z), big("east", True)))
    blocks += [B((x, y, z), "water[level=0]") for y in range(2, 6)]
    actions += [meal(2, (x, 1, z)), meal(4, (x, 2, z)), meal(6, (x, 1, z))]
    emit(name, 10, ((0, 0, 0), (10, 7, 6)), fill, blocks, actions, settings)


# ---------------------------------------------------------------------------------------------
# Sea pickle: pickles on the coral around it

def sea_pickle(name, coral, uses, settings=None):
    fill = [F((0, 0, 0), (6, 0, 6), "glass"), F((1, 0, 1), (5, 0, 5), coral),
            F((0, 1, 0), (6, 1, 6), "glass"), F((1, 1, 1), (5, 1, 5), "water[level=0]"),
            F((0, 2, 0), (6, 2, 6), "glass"), F((8, 0, 0), (10, 0, 2), "stone")]
    blocks = [B((3, 1, 3), "sea_pickle[pickles=1,waterlogged=true]"),
              B((1, 1, 1), "stone"), B((5, 1, 4), "sea_pickle[pickles=2,waterlogged=true]"),
              # a dead pickle on coral and a live one on stone: not valid targets
              B((9, 0, 1), coral), B((9, 1, 1), "sea_pickle[pickles=1,waterlogged=false]"),
              B((8, 1, 1), "sea_pickle[pickles=3,waterlogged=false]")]
    actions = [meal(t, (3, 1, 3)) for t in uses]
    actions += [meal(2, (9, 1, 1)), meal(2, (8, 1, 1)), meal(3, (5, 1, 4))]
    emit(name, max(uses) + 4, ((0, 0, 0), (10, 3, 6)), fill, blocks, actions, settings)


# ---------------------------------------------------------------------------------------------
# Bushes, firefly bushes and tall dry grass spread to a shuffled side

def bushes(name, settings=None):
    fill = [F((0, 0, 0), (14, 0, 4), "dirt"), F((0, 0, 6), (14, 0, 10), "sand")]
    blocks, actions = [], []
    for x, plant in [(2, "bush"), (7, "firefly_bush"), (12, "bush")]:
        blocks.append(B((x, 1, 2), plant))
        actions += [meal(t, (x, 1, 2)) for t in (1, 2, 3, 4, 5)]
    # the bush at x = 12 has stone on three sides, then on all four
    blocks += [B((11, 1, 2), "stone"), B((13, 1, 2), "stone"), B((12, 1, 1), "stone")]
    actions.append({"tick": 3, "type": "set", "pos": [12, 1, 3], "state": S + "cobblestone"})
    for x in (2, 7):
        blocks.append(B((x, 1, 8), "tall_dry_grass"))
        actions += [meal(t, (x, 1, 8)) for t in (1, 2, 3, 4, 5, 6)]
    blocks.append(B((12, 1, 8), "short_dry_grass"))
    actions += [meal(1, (12, 1, 8)), meal(3, (12, 1, 8))]
    # tall dry grass with glass on three sides and a dirt cell, where short dry grass cannot stand
    blocks += [B((7, 1, 7), "glass"), B((6, 1, 8), "glass"), B((8, 1, 8), "glass"),
               B((7, 0, 9), "dirt")]
    emit(name, 10, ((0, 0, 0), (14, 3, 10)), fill, blocks, actions, settings)


# ---------------------------------------------------------------------------------------------
# Glow lichen: MultifaceSpreader

def glow_lichen(name, uses, settings=None):
    fill = [F((0, 0, 0), (12, 0, 8), "stone")]
    blocks, actions = [], []
    # on the floor, open around
    blocks.append(B((2, 1, 2), lichen(down=True)))
    # in a corner of two walls
    blocks += [B((6, 1, 1), "stone"), B((6, 2, 1), "stone"), B((5, 1, 2), "stone"),
               B((5, 2, 2), "stone"), B((6, 1, 2), lichen(down=True, north=True))]
    # on the side of a pillar, above the floor
    blocks += [B((10, y, 2), "stone") for y in range(1, 5)]
    blocks.append(B((10, 3, 3), lichen(north=True)))
    # under a ceiling
    blocks += [B((x, 4, z), "stone") for x in range(1, 4) for z in range(5, 8)]
    blocks.append(B((2, 3, 6), lichen(up=True)))
    # in a cell of glass, which holds lichen as stone does
    blocks += [B((8, 1, 6), lichen(down=True)), B((7, 1, 6), "glass"), B((9, 1, 6), "glass"),
               B((8, 1, 5), "glass"), B((8, 1, 7), "glass"), B((8, 2, 6), "glass")]
    for t in uses:
        for pos in [(2, 1, 2), (6, 1, 2), (10, 3, 3), (2, 3, 6)]:
            actions.append(meal(t, pos))
    actions.append(meal(2, (8, 1, 6)))
    # waterlogged lichen in water sources held by glass
    x, z = 5, 6
    blocks += [B((x, 1, z), lichen(True, down=True)), B((x + 1, 1, z), "water[level=0]"),
               B((x, 1, z - 1), "water[level=0]")]
    for p in [(x - 1, 1, z), (x + 2, 1, z), (x, 1, z + 1), (x + 1, 1, z + 1), (x + 1, 1, z - 1),
              (x, 1, z - 2), (x - 1, 1, z - 1)]:
        blocks.append(B(p, "glass"))
    blocks += [B((x, 2, z), "glass"), B((x + 1, 2, z), "glass"), B((x, 2, z - 1), "glass")]
    actions += [meal(t, (x, 1, z)) for t in uses]
    emit(name, max(uses) + 4, ((0, 0, 0), (12, 5, 8)), fill, blocks, actions, settings)


# ---------------------------------------------------------------------------------------------
# Pale moss carpet: bone meal puts the upper part on it

def mossy_carpet(name, settings=None):
    fill = [F((0, 0, 0), (12, 0, 4), "stone")]
    blocks, actions = [], []
    # walls to the north and west
    blocks += [B((1, 1, 2), "stone"), B((1, 2, 2), "stone"), B((2, 1, 1), "stone"),
               B((2, 2, 1), "stone"), B((2, 1, 2), carpet(north="low", west="low"))]
    actions += [meal(1, (2, 1, 2)), meal(3, (2, 1, 2))]
    # a wall to the east only one block high: no side for the upper part
    blocks += [B((6, 1, 2), "stone"), B((5, 1, 2), carpet(east="low"))]
    actions.append(meal(1, (5, 1, 2)))
    # a wall to the south, with short grass above the carpet (replaceable)
    blocks += [B((8, 1, 3), "stone"), B((8, 2, 3), "stone"), B((8, 1, 2), carpet(south="low")),
               B((8, 2, 2), "short_grass")]
    actions.append(meal(2, (8, 1, 2)))
    # stone above the carpet
    blocks += [B((11, 1, 3), "stone"), B((11, 2, 3), "stone"), B((11, 1, 2), carpet(south="low")),
               B((11, 2, 2), "stone")]
    actions.append(meal(2, (11, 1, 2)))
    # bone meal on an upper part
    blocks += [B((4, 1, 0), "stone"), B((4, 2, 0), "stone"), B((4, 1, 1), carpet(north="tall")),
               B((4, 2, 1), carpet(bottom=False, north="low"))]
    actions.append(meal(2, (4, 2, 1)))
    emit(name, 6, ((0, 0, 0), (12, 4, 4)), fill, blocks, actions, settings)


# ---------------------------------------------------------------------------------------------
# Dispensers with bone meal

def dispensers(name, settings=None):
    fill = [F((0, 0, 0), (22, 0, 4), "stone")]
    blocks, actions = [], []
    meal4 = '{Items:[{Slot:0b,id:"minecraft:bone_meal",count:4}]}'

    def dispenser(x):
        blocks.append(B((x, 1, 1), "dispenser[facing=south,triggered=false]", meal4))
        for t in (1, 7, 13, 19):
            actions.append({"tick": t, "type": "set", "pos": [x, 1, 0],
                            "state": S + "redstone_block"})
            actions.append({"tick": t + 2, "type": "destroy", "pos": [x, 1, 0]})

    # small dripleaf on clay
    dispenser(1)
    blocks += [B((1, 0, 2), "clay"), B((1, 1, 2), small("north", "lower")),
               B((1, 2, 2), small("north", "upper"))]
    # big dripleaf on clay
    dispenser(4)
    blocks += [B((4, 0, 2), "clay"), B((4, 1, 2), big("west"))]
    # a sea pickle on coral in a closed cell of glass
    dispenser(7)
    blocks += [B((7, 0, 2), "brain_coral_block"),
               B((7, 1, 2), "sea_pickle[pickles=1,waterlogged=true]"), B((6, 1, 2), "glass"),
               B((8, 1, 2), "glass"), B((7, 1, 3), "glass"), B((7, 2, 2), "glass")]
    # a bush on dirt
    dispenser(10)
    blocks += [B((10, 0, 2), "dirt"), B((10, 0, 3), "dirt"), B((9, 0, 2), "dirt"),
               B((11, 0, 2), "dirt"), B((10, 1, 2), "bush")]
    # tall dry grass on sand
    dispenser(13)
    blocks += [B((13, 0, 2), "sand"), B((12, 0, 2), "sand"), B((14, 0, 2), "sand"),
               B((13, 0, 3), "sand"), B((13, 1, 2), "tall_dry_grass")]
    # glow lichen on the floor
    dispenser(16)
    blocks.append(B((16, 1, 2), lichen(down=True)))
    # a pale moss carpet against a wall
    dispenser(19)
    blocks += [B((19, 1, 3), "stone"), B((19, 2, 3), "stone"), B((19, 1, 2), carpet(south="low"))]
    # a firefly bush on dirt
    dispenser(22)
    blocks += [B((22, 0, 2), "dirt"), B((21, 0, 2), "dirt"), B((22, 0, 3), "dirt"),
               B((22, 1, 2), "firefly_bush")]
    emit(name, 26, ((-1, -1, 0), (23, 10, 5)), fill, blocks, actions, settings)


# ---------------------------------------------------------------------------------------------
# Eyeblossoms and the time of day

def eyeblossoms(name, kind, settings):
    fill = [F((0, 0, 0), (12, 0, 12), "dirt")]
    blocks = []
    # a cluster, so that a change tells its neighbours
    for x in range(2, 6):
        for z in range(2, 6):
            if (x + z) % 2 == 0 or x == 3:
                blocks.append(B((x, 1, z), kind + "_eyeblossom"))
    for x, z in [(9, 2), (10, 9), (3, 10), (8, 6)]:
        blocks.append(B((x, 1, z), kind + "_eyeblossom"))
    other = "closed" if kind == "open" else "open"
    blocks += [B((11, 1, 11), other + "_eyeblossom"), B((7, 1, 9), other + "_eyeblossom")]
    for x, z in [(1, 8), (11, 4), (6, 11)]:
        blocks.append(B((x, 1, z), f"potted_{kind}_eyeblossom"))
    blocks.append(B((9, 1, 11), f"potted_{other}_eyeblossom"))
    emit(name, 70, ((0, 0, 0), (12, 3, 12)), fill, blocks, [], settings)


small_dripleaf("small-dripleaf-hand")
small_dripleaf("small-dripleaf-hand-random-ticks", {"randomTickSpeed": 100})
big_dripleaf("big-dripleaf-hand")
sea_pickle("sea-pickle-hand", "tube_coral_block", [1, 2, 3, 4, 5, 6, 7, 8])
sea_pickle("sea-pickle-hand-fire", "fire_coral_block", [2, 4, 6, 8, 10, 12],
           {"randomTickSpeed": 50})
bushes("bush-spread-hand")
bushes("bush-spread-hand-random-ticks", {"randomTickSpeed": 100})
glow_lichen("glow-lichen-hand", [1, 2, 3, 4, 5, 6])
glow_lichen("glow-lichen-hand-random-ticks", [2, 4, 6, 8], {"randomTickSpeed": 100})
mossy_carpet("mossy-carpet-hand")
dispensers("dispenser-bone-meal")
eyeblossoms("eyeblossom-day", "open", {"randomTickSpeed": 400, "dayTime": 6000})
eyeblossoms("eyeblossom-night", "closed", {"randomTickSpeed": 400, "dayTime": 18000})
eyeblossoms("eyeblossom-dusk", "closed", {"randomTickSpeed": 400, "dayTime": 12570,
                                          "advanceTime": True})
eyeblossoms("eyeblossom-dawn", "open", {"randomTickSpeed": 400, "dayTime": 23380,
                                        "advanceTime": True})
