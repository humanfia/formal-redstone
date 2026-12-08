#!/usr/bin/env python3
"""Writes the scenarios of `conformance/data/scenarios/projectile` about wind charges, fireballs and
projectiles in fluids (the names start with `wind-`, `breeze-`, `fireball-`, `water-` and
`lava-`).

    python3 conformance/data/palettes/wind_charge_gen.py [outdir] [--list]

(`--list` prints the files written.)

* `wind-<block>-<where>`: a wind charge comes down on a stone floor next to a block that its
  burst triggers (a lever, a button, a door, a trapdoor, a fence gate, a bell, a candle), one
  block away (`d1`), two blocks away (`d2`), on the diagonal (`diag`) or on the block itself
  (`on`). Two blocks away some of the rays of the burst reach the block and some do not, so the
  outcome depends on the level's random number generator.
* `breeze-*`: the same with the wind charge of a breeze, whose burst is larger.
* `wind-push-*`: entities next to a burst. `wind-wall-*`: bedrock and barriers stop the burst.
* `fireball-small-*`: a small fireball lights TNT, a campfire, a candle, or a fire in front of
  the block it hits. `fireball-large-*`: a large fireball explodes.
* `water-*`, `lava-*`: arrows, tridents, snowballs, eggs, fireballs and wind charges in a pool.

A summoned fireball or wind charge has the acceleration 0.1 unless its data says otherwise
(`acceleration_power`); the game makes wind charges with none, so most scenarios say 0.

A scenario named in `PENDING` is written to `conformance/data/pending/scenarios/projectile` instead: one
the model does not reproduce yet (see `formal/Redstone/Redstone/Entity/Projectile.lean`). There is none now.

Record with `conformance/recorder/record.sh conformance/data/scenarios/projectile/<name>.json ...`.
"""
import json
import os
import sys

args = [a for a in sys.argv[1:] if not a.startswith("--")]
out = args[0] if args else os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "..", "scenarios", "projectile")
pending = os.path.join(out, "..", "..", "pending", "scenarios", os.path.basename(out))
os.makedirs(out, exist_ok=True)

PENDING = set()

STONE = "minecraft:stone"
OBSIDIAN = "minecraft:obsidian"
written = []


def fill(a, b, state):
    return {"min": list(a), "max": list(b), "state": state}


def block(pos, state, nbt=None):
    b = {"pos": list(pos), "state": state}
    if nbt:
        b["nbt"] = nbt
    return b


def entity(kind, pos, nbt=None):
    e = {"type": "minecraft:" + kind, "pos": list(pos)}
    if nbt:
        e["nbt"] = nbt
    return e


def motion(v, extra=""):
    return "{Motion:[%sd,%sd,%sd]%s}" % (v[0], v[1], v[2], extra)


def wind(pos, v, kind="wind_charge", accel="0.0"):
    extra = "" if accel is None else ",acceleration_power:%sd" % accel
    return entity(kind, pos, motion(v, extra))


def fireball(pos, v, kind="small_fireball", accel="0.0", extra=""):
    extra = ("" if accel is None else ",acceleration_power:%sd" % accel) + extra
    return entity(kind, pos, motion(v, extra))


def write(name, ticks, box, fills, blocks, entities, actions=None, settings=None):
    s = {"name": name, "ticks": ticks, "box": {"min": [0, 0, 0], "max": list(box)}}
    if settings:
        s["settings"] = settings
    # a box among the blocks is a fill
    fills = fills + [b for b in blocks if "min" in b]
    blocks = [b for b in blocks if "min" not in b]
    s.update({"fill": fills, "blocks": blocks, "entities": entities, "actions": actions or []})
    where = out
    if name in PENDING:
        where = pending
        os.makedirs(pending, exist_ok=True)
    with open(os.path.join(where, name + ".json"), "w") as f:
        json.dump(s, f, indent=1)
        f.write("\n")
    written.append(os.path.join(where, name + ".json"))


FLOOR = [fill((0, 0, 0), (6, 0, 6), STONE)]
BOX = (6, 5, 6)

# --- the blocks a burst triggers, at (3, 1, 3) -----------------------------------------------

def door(name, open_="false", powered="false"):
    return [
        block((3, 1, 3), "minecraft:%s[facing=north,half=lower,hinge=left,open=%s,powered=%s]"
              % (name, open_, powered)),
        block((3, 2, 3), "minecraft:%s[facing=north,half=upper,hinge=left,open=%s,powered=%s]"
              % (name, open_, powered)),
    ]


def trapdoor(name, open_="false", powered="false"):
    return [block((3, 1, 3),
                  "minecraft:%s[facing=north,half=bottom,open=%s,powered=%s,waterlogged=false]"
                  % (name, open_, powered))]


LAMP = block((2, 0, 3), "minecraft:redstone_lamp[lit=false]")

KINDS = {
    "lever": [block((3, 1, 3), "minecraft:lever[face=floor,facing=north,powered=false]"), LAMP],
    "lever-on": [block((3, 1, 3), "minecraft:lever[face=floor,facing=north,powered=true]"),
                 block((2, 0, 3), "minecraft:redstone_lamp[lit=true]")],
    "button-stone": [
        block((3, 1, 3), "minecraft:stone_button[face=floor,facing=north,powered=false]"), LAMP],
    "button-oak-wall": [
        block((2, 1, 3), STONE),
        block((3, 1, 3), "minecraft:oak_button[face=wall,facing=east,powered=false]"),
        block((1, 1, 3), "minecraft:redstone_lamp[lit=false]")],
    "door-oak": door("oak_door"),
    "door-oak-open": door("oak_door", "true"),
    "door-iron": door("iron_door"),
    "door-copper": door("copper_door"),
    "trapdoor-oak": trapdoor("oak_trapdoor"),
    "trapdoor-iron": trapdoor("iron_trapdoor"),
    "trapdoor-copper-open": trapdoor("copper_trapdoor", "true"),
    "gate-oak": [block((3, 1, 3),
                       "minecraft:oak_fence_gate[facing=north,in_wall=false,open=false,powered=false]")],
    "gate-open": [block((3, 1, 3),
                        "minecraft:birch_fence_gate[facing=east,in_wall=false,open=true,powered=false]")],
    "bell": [block((3, 1, 3), "minecraft:bell[attachment=floor,facing=north,powered=false]")],
    "candle": [block((3, 1, 3), "minecraft:candle[candles=1,lit=true,waterlogged=false]")],
    "candles-red": [block((3, 1, 3), "minecraft:red_candle[candles=3,lit=true,waterlogged=false]")],
    "candle-cake": [block((3, 1, 3), "minecraft:candle_cake[lit=true]")],
}

# where the wind charge comes down: the column, and the speed
WHERE = {
    "d1": ((4.5, 3.0, 3.5), (0.0, -0.4, 0.0)),
    "d2": ((5.5, 3.0, 3.5), (0.0, -0.4, 0.0)),
    "diag": ((4.5, 3.0, 4.5), (0.0, -0.4, 0.0)),
    "on": ((3.5, 4.0, 3.5), (0.0, -0.5, 0.0)),
    "side": ((6.3, 1.4, 3.4), (-0.6, 0.0, 0.0)),
}

for kind, blocks in KINDS.items():
    wheres = ["d1", "d2", "diag", "on"]
    if kind in ("lever", "door-oak", "trapdoor-oak", "gate-oak", "bell"):
        wheres.append("side")
    if kind in ("lever-on", "door-oak-open", "door-copper", "trapdoor-copper-open", "gate-open",
                "candles-red"):
        wheres = ["d1", "d2"]
    for where in wheres:
        pos, v = WHERE[where]
        write("wind-%s-%s" % (kind, where), 16, BOX, FLOOR, blocks, [wind(pos, v)])

# what is powered does not move
write("wind-door-powered", 14, BOX, FLOOR, door("oak_door", "true", "true"),
      [wind(*WHERE["d1"])])
write("wind-trapdoor-powered", 14, BOX, FLOOR, trapdoor("oak_trapdoor", "false", "true"),
      [wind(*WHERE["d1"])])
write("wind-button-pressed", 14, BOX, FLOOR,
      [block((3, 1, 3), "minecraft:stone_button[face=floor,facing=north,powered=true]")],
      [wind(*WHERE["d1"])])
write("wind-candle-unlit", 14, BOX, FLOOR,
      [block((3, 1, 3), "minecraft:candle[candles=2,lit=false,waterlogged=false]")],
      [wind(*WHERE["d1"])])

# the wind charge of a breeze
for kind in ("lever", "button-stone", "door-oak", "trapdoor-oak", "gate-oak", "bell", "candle"):
    for where in ("d1", "d2"):
        pos, v = WHERE[where]
        write("breeze-%s-%s" % (kind, where), 16, BOX, FLOOR, KINDS[kind],
              [wind(pos, v, "breeze_wind_charge")])

# several blocks at once, and a circuit
many = [
    block((1, 1, 3), "minecraft:lever[face=floor,facing=east,powered=false]"),
    block((5, 1, 3), "minecraft:stone_button[face=floor,facing=north,powered=false]"),
    block((3, 1, 1), "minecraft:oak_trapdoor[facing=south,half=bottom,open=false,powered=false,waterlogged=false]"),
    block((3, 1, 5), "minecraft:oak_fence_gate[facing=north,in_wall=false,open=false,powered=false]"),
    block((2, 1, 2), "minecraft:candle[candles=4,lit=true,waterlogged=false]"),
    block((4, 1, 4), "minecraft:bell[attachment=floor,facing=east,powered=false]"),
    block((1, 0, 2), "minecraft:redstone_lamp[lit=false]"),
    block((5, 0, 4), "minecraft:redstone_lamp[lit=false]"),
]
write("wind-many", 40, BOX, FLOOR, many, [wind((3.5, 4.0, 3.5), (0.0, -0.5, 0.0))])
write("breeze-many", 40, BOX, FLOOR, many,
      [wind((3.5, 4.0, 3.5), (0.0, -0.5, 0.0), "breeze_wind_charge")])
write("wind-many-two", 40, BOX, FLOOR, many,
      [wind((3.5, 4.0, 3.5), (0.0, -0.5, 0.0)), wind((2.5, 5.0, 3.5), (0.0, -0.3, 0.0))])

# flight: the acceleration of a summoned charge, a slanted way, a wall, the ceiling
write("wind-flight-accel", 20, (9, 5, 6), [fill((0, 0, 0), (9, 0, 6), STONE)],
      [block((9, 1, 3), STONE), block((9, 2, 3), STONE)],
      [wind((0.5, 1.5, 3.5), (0.2, 0.0, 0.0), accel=None)])
write("wind-flight-slant", 20, BOX, FLOOR, KINDS["lever"],
      [wind((0.5, 4.2, 1.5), (0.3, -0.35, 0.25))])
write("wind-flight-rest", 10, BOX, FLOOR, [], [wind((3.5, 2.0, 3.5), (0.0, 0.0, 0.0), accel=None)])
write("wind-ceiling", 14, BOX, FLOOR,
      [block((3, 4, 3), STONE),
       block((3, 3, 3), "minecraft:lever[face=ceiling,facing=north,powered=false]"),
       block((4, 4, 3), STONE),
       block((2, 4, 3), "minecraft:redstone_lamp[lit=false]")],
      [wind((4.5, 1.5, 3.5), (0.0, 0.5, 0.0))])
write("wind-above-world", 6, BOX, FLOOR, [], [wind((3.5, 351.5, 3.5), (0.0, 0.1, 0.0))])
write("breeze-flight-accel", 20, (9, 5, 6), [fill((0, 0, 0), (9, 0, 6), STONE)],
      [block((9, 1, 3), STONE), block((9, 2, 3), STONE),
       block((7, 1, 3), "minecraft:lever[face=floor,facing=north,powered=false]")],
      [wind((0.5, 1.5, 3.5), (0.2, 0.0, 0.0), "breeze_wind_charge", accel=None)])

# bedrock and barriers stop the burst
for name, state in (("bedrock", "minecraft:bedrock"), ("barrier", "minecraft:barrier[waterlogged=false]"),
                    ("obsidian", OBSIDIAN)):
    write("wind-wall-" + name, 16, BOX, FLOOR,
          [block((3, 1, 3), "minecraft:lever[face=floor,facing=north,powered=false]"),
           LAMP,
           fill((4, 1, 2), (4, 3, 4), state)],
          [wind((5.5, 3.0, 3.5), (0.0, -0.4, 0.0))])

# entities next to a burst
write("wind-push-tnt", 30, BOX, FLOOR, [],
      [entity("tnt", (3.5, 1.0, 3.5), "{fuse:80s}"), wind(*WHERE["d1"])])
write("wind-push-item", 30, BOX, FLOOR, [],
      [entity("item", (3.5, 1.0, 3.5), "{Item:{id:\"minecraft:stone\",count:1}}"),
       wind(*WHERE["d1"])])
write("wind-push-falling", 30, BOX, FLOOR, [],
      [entity("falling_block", (3.5, 4.0, 3.5), "{BlockState:{Name:\"minecraft:sand\"},Time:1}"),
       wind((4.5, 3.4, 3.5), (0.0, -0.4, 0.0))])
write("wind-push-arrow-ground", 20, BOX, FLOOR, [],
      [entity("arrow", (3.5, 1.0, 3.5), "{inGround:1b,inBlockState:{Name:\"minecraft:stone\"}}"),
       wind(*WHERE["d1"])])
write("wind-push-wind", 20, BOX, FLOOR, [],
      [wind((3.5, 1.5, 3.5), (0.0, 0.0, 0.0)), wind(*WHERE["d1"])])
write("wind-push-fireball", 20, BOX, FLOOR, [],
      [fireball((3.5, 1.5, 3.5), (0.0, 0.0, 0.0)), wind(*WHERE["d1"])])
write("wind-push-armor-stand", 20, BOX, FLOOR, [],
      [entity("armor_stand", (3.5, 1.0, 3.5), "{NoGravity:1b}"), wind(*WHERE["d1"])])
# the minecart is five blocks from the charge: with a projectile in flight within four blocks
# the model of minecarts gives up
write("breeze-push-minecart", 30, (8, 5, 6), [fill((0, 0, 0), (8, 0, 6), STONE)],
      [block((x, 1, 3), "minecraft:rail[shape=east_west,waterlogged=false]") for x in (0, 1, 2, 3)],
      [entity("minecart", (2.5, 1.0625, 3.5)),
       wind((7.5, 3.0, 3.5), (0.0, -0.4, 0.0), "breeze_wind_charge")])
write("breeze-push-tnt", 30, BOX, FLOOR, [],
      [entity("tnt", (2.5, 1.0, 3.5), "{fuse:80s}"),
       wind((4.5, 3.0, 3.5), (0.0, -0.4, 0.0), "breeze_wind_charge")])

# --- small fireballs -----------------------------------------------------------------------

DOWN = ((3.5, 3.6, 3.5), (0.0, -0.5, 0.0))
OFLOOR = [fill((0, 0, 0), (6, 0, 6), OBSIDIAN)]

write("fireball-small-tnt", 30, BOX, OFLOOR, [block((3, 1, 3), "minecraft:tnt[unstable=false]")],
      [fireball(*DOWN)])
write("fireball-small-tnt-side", 30, BOX, OFLOOR,
      [block((5, 1, 3), "minecraft:tnt[unstable=false]")],
      [fireball((1.5, 1.5, 3.5), (0.6, 0.0, 0.0))])
write("fireball-small-campfire", 20, BOX, FLOOR,
      [block((3, 1, 3), "minecraft:campfire[facing=north,lit=false,signal_fire=false,waterlogged=false]")],
      [fireball(*DOWN)])
write("fireball-small-campfire-soul", 20, BOX, FLOOR,
      [block((3, 1, 3), "minecraft:soul_campfire[facing=east,lit=false,signal_fire=false,waterlogged=false]")],
      [fireball((0.5, 1.2, 3.5), (0.5, 0.0, 0.0))])
write("fireball-small-campfire-wet", 20, BOX, FLOOR,
      [block((3, 1, 3), "minecraft:campfire[facing=north,lit=false,signal_fire=false,waterlogged=true]")],
      [fireball(*DOWN)])
write("fireball-small-candle", 20, BOX, FLOOR,
      [block((3, 1, 3), "minecraft:candle[candles=4,lit=false,waterlogged=false]")],
      [fireball(*DOWN)])
write("fireball-small-candle-cake", 20, BOX, FLOOR,
      [block((3, 1, 3), "minecraft:candle_cake[lit=false]")],
      [fireball(*DOWN)])
write("fireball-small-floor", 25, BOX, FLOOR, [], [fireball(*DOWN)])
write("fireball-small-floor-accel", 25, BOX, FLOOR, [],
      [fireball((3.5, 4.6, 3.5), (0.0, -0.1, 0.0), accel=None)])
write("fireball-small-netherrack", 25, BOX, FLOOR, [block((3, 0, 3), "minecraft:netherrack")],
      [fireball(*DOWN)])
write("fireball-small-soul-sand", 25, BOX, FLOOR, [block((3, 0, 3), "minecraft:soul_sand")],
      [fireball(*DOWN)])
write("fireball-small-wall", 25, BOX, FLOOR, [fill((5, 1, 2), (5, 3, 4), STONE)],
      [fireball((1.5, 1.5, 3.5), (0.5, 0.0, 0.0))])
write("fireball-small-wall-high", 25, BOX, FLOOR, [fill((5, 1, 2), (5, 3, 4), STONE)],
      [fireball((1.5, 3.5, 3.5), (0.5, 0.0, 0.0))])
write("fireball-small-ceiling", 20, BOX, FLOOR, [fill((2, 4, 2), (4, 4, 4), STONE)],
      [fireball((3.5, 1.5, 3.5), (0.0, 0.5, 0.0))])
write("fireball-small-planks", 25, BOX, FLOOR, [fill((5, 1, 2), (5, 3, 4), "minecraft:oak_planks")],
      [fireball((1.5, 2.5, 3.5), (0.5, 0.0, 0.0))])
write("fireball-small-flight", 20, (9, 5, 6), [fill((0, 0, 0), (9, 0, 6), STONE)], [],
      [fireball((0.5, 2.5, 3.5), (0.1, 0.05, 0.02), accel=None)])
write("fireball-small-rest", 10, BOX, FLOOR, [],
      [fireball((3.5, 2.0, 3.5), (0.0, 0.0, 0.0), accel=None)])

# --- large fireballs -------------------------------------------------------------------------

write("fireball-large-obsidian", 30, BOX, OFLOOR, [],
      [fireball(*DOWN, kind="fireball")])
write("fireball-large-tnt", 30, BOX, OFLOOR, [block((3, 1, 3), "minecraft:tnt[unstable=false]")],
      [fireball(*DOWN, kind="fireball")])
write("fireball-large-glass", 30, BOX, OFLOOR,
      [fill((2, 1, 2), (4, 1, 4), "minecraft:glass")],
      [fireball(*DOWN, kind="fireball")])
write("fireball-large-power", 30, BOX, OFLOOR,
      [fill((2, 1, 2), (4, 1, 4), "minecraft:glass"),
       block((3, 1, 3), "minecraft:tnt[unstable=false]")],
      [fireball(*DOWN, kind="fireball", extra=",ExplosionPower:2b")])
write("fireball-large-flight", 20, (9, 5, 6), [fill((0, 0, 0), (9, 0, 6), OBSIDIAN)], [],
      [fireball((0.5, 2.5, 3.5), (0.1, 0.05, 0.02), kind="fireball", accel=None)])
write("fireball-large-floor-stone", 30, BOX, FLOOR, [], [fireball(*DOWN, kind="fireball")])
write("fireball-large-dirt", 30, BOX, OFLOOR, [fill((2, 1, 2), (4, 1, 4), "minecraft:dirt")],
      [fireball(*DOWN, kind="fireball")])
write("fireball-large-side", 30, BOX, OFLOOR,
      [fill((5, 1, 2), (5, 3, 4), "minecraft:glass"),
       block((4, 1, 3), "minecraft:tnt[unstable=false]")],
      [fireball((1.5, 2.5, 3.5), (0.5, 0.0, 0.0), kind="fireball")])
# a decorated pot: a wind charge and a fireball shatter it (`DecoratedPotBlock.onProjectileHit`)
POT = [block((3, 1, 3), "minecraft:decorated_pot[cracked=false,facing=north,waterlogged=false]")]
write("wind-pot", 20, BOX, FLOOR, POT, [wind((1.5, 1.6, 3.5), (0.5, 0.0, 0.0))])
write("breeze-pot", 20, BOX, FLOOR, POT,
      [wind((1.5, 1.6, 3.5), (0.5, 0.0, 0.0), kind="breeze_wind_charge")])
write("fireball-small-pot", 20, BOX, FLOOR, POT, [fireball((1.5, 1.6, 3.5), (0.5, 0.0, 0.0))])
write("wind-tnt-block", 20, BOX, FLOOR, [block((3, 1, 3), "minecraft:tnt[unstable=false]")],
      [wind(*WHERE["on"])])
write("wind-water-lever", 20, (6, 7, 6),
      [fill((0, 0, 0), (6, 1, 6), STONE), fill((1, 1, 1), (5, 1, 5), "minecraft:water[level=0]")],
      [block((3, 3, 3), STONE),
       block((3, 2, 3), "minecraft:lever[face=ceiling,facing=north,powered=false]"),
       block((2, 3, 3), "minecraft:redstone_lamp[lit=false]")],
      [wind((4.5, 4.0, 3.5), (0.0, -0.4, 0.0))])

# --- projectiles in fluids -------------------------------------------------------------------

def pool(kind, depth=3):
    """A 5 x 5 pool of sources, `depth` deep, in a block of stone that is 7 x 7."""
    return [fill((0, 0, 0), (6, depth, 6), STONE),
            fill((1, 1, 1), (5, depth, 5), "minecraft:%s[level=0]" % kind)]


PBOX = (6, 7, 6)
DIVE = (3.5, 6.0, 3.5)

write("water-arrow-dive", 60, PBOX, pool("water"), [],
      [entity("arrow", DIVE, motion((0.1, -0.5, 0.05)))])
write("water-arrow-steep", 40, PBOX, pool("water"), [],
      [entity("arrow", DIVE, motion((0.0, -1.5, 0.0)))])
write("water-arrow-burning", 60, PBOX, pool("water"), [],
      [entity("arrow", DIVE, motion((0.1, -0.5, 0.05), ",Fire:200s"))])
write("water-arrow-inside", 40, PBOX, pool("water"), [],
      [entity("arrow", (1.5, 3.4, 3.5), motion((0.8, 0.0, 0.0)))])
write("water-arrow-exit", 60, PBOX, pool("water"), [],
      [entity("arrow", (3.5, 1.5, 3.5), motion((0.2, 1.6, 0.0)))])
write("water-arrow-skim", 40, PBOX, pool("water"), [],
      [entity("arrow", (0.5, 4.3, 3.5), motion((0.7, -0.05, 0.1)))])
write("water-arrow-shallow", 40, PBOX, pool("water", 1), [],
      [entity("arrow", (3.5, 4.0, 3.5), motion((0.3, -0.2, 0.0)))])
write("water-spectral-dive", 50, PBOX, pool("water"), [],
      [entity("spectral_arrow", DIVE, motion((-0.1, -0.4, 0.1)))])
write("water-trident-dive", 50, PBOX, pool("water"), [],
      [entity("trident", DIVE, motion((0.1, -0.5, 0.05)))])
write("water-snowball-dive", 40, PBOX, pool("water"), [],
      [entity("snowball", DIVE, motion((0.1, -0.5, 0.05)))])
write("water-snowball-burning", 40, PBOX, pool("water"), [],
      [entity("snowball", DIVE, motion((0.1, -0.5, 0.05), ",Fire:200s"))])
write("water-snowball-inside", 40, PBOX, pool("water"), [],
      [entity("snowball", (1.5, 3.4, 3.5), motion((0.8, 0.1, 0.0)))])
write("water-egg-dive", 40, PBOX, pool("water"), [],
      [entity("egg", DIVE, motion((0.0, -0.5, 0.1)))])
write("water-two-arrows", 60, PBOX, pool("water"), [],
      [entity("arrow", DIVE, motion((0.1, -0.5, 0.05))),
       entity("arrow", (2.5, 5.0, 2.5), motion((0.05, -0.2, 0.1)))])
write("water-fireball-small", 40, PBOX, pool("water"), [],
      [fireball(DIVE, (0.05, -0.4, 0.0))])
write("water-fireball-small-accel", 40, PBOX, pool("water"), [],
      [fireball(DIVE, (0.05, -0.2, 0.0), accel=None)])
write("water-wind", 40, PBOX, pool("water"), [], [wind(DIVE, (0.05, -0.3, 0.0))])
write("water-wind-inside", 40, PBOX, pool("water"), [],
      [wind((1.5, 2.5, 3.5), (0.3, 0.0, 0.0))])
write("lava-arrow-dive", 60, PBOX, pool("lava"), [],
      [entity("arrow", DIVE, motion((0.1, -0.5, 0.05)))])
write("lava-snowball-dive", 40, PBOX, pool("lava"), [],
      [entity("snowball", DIVE, motion((0.1, -0.5, 0.05)))])
write("lava-arrow-shallow", 40, PBOX, pool("lava", 1), [],
      [entity("arrow", (3.5, 4.0, 3.5), motion((0.3, -0.2, 0.0)))])
write("lava-wind", 40, PBOX, pool("lava"), [], [wind(DIVE, (0.05, -0.3, 0.0))])

# a channel one block wide: a source and the levels it spreads into, between glass
CHANNEL = ([fill((0, 0, 0), (9, 0, 2), STONE), fill((0, 1, 0), (9, 1, 2), "minecraft:glass")],
           [block((1 + k, 1, 1), "minecraft:water[level=%d]" % k) for k in range(8)])
write("water-arrow-channel", 60, (9, 4, 2), CHANNEL[0], CHANNEL[1],
      [entity("arrow", (2.5, 3.5, 1.5), motion((0.0, -0.3, 0.0)))])
write("water-arrow-channel-along", 60, (9, 4, 2), CHANNEL[0], CHANNEL[1],
      [entity("arrow", (1.5, 1.5, 1.5), motion((0.4, 0.0, 0.0)))])
write("water-snowball-channel", 40, (9, 4, 2), CHANNEL[0], CHANNEL[1],
      [entity("snowball", (4.5, 3.5, 1.5), motion((0.0, -0.1, 0.0)))])

if "--list" in sys.argv:
    print("\n".join(written))
