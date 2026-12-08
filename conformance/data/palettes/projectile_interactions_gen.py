#!/usr/bin/env python3
"""Writes the scenarios of `conformance/data/scenarios/projectile-interactions`: projectiles that pass
through fire, hit minecarts, are moved by pistons, meet bubble columns and are lifted out of
farmland that turns to dirt.

    python3 conformance/data/palettes/projectile_interactions_gen.py [outdir] [--list]

(`--list` prints the files written.)

* `fire-*`: an arrow, a snowball or a dispenser's arrow passes through fire or soul fire and
  then hits TNT, a campfire, a candle or a TNT minecart; a small fireball passes through powder
  snow, which it melts.
* `cart-*`: arrows, burning arrows, snowballs, small and large fireballs and wind charges hit a
  minecart, a TNT minecart or a chest minecart on a rail. `cart-rail-crossing`: a dispenser
  shoots arrows across a rail line on which a minecart runs.
* `piston-*`: a piston pushes the block an arrow sticks in, or a slime block, or moves it away; a
  piston pushes a block into the way of an arrow in flight; a slime block launches an arrow; an
  arrow sticks in a flying machine.
* `bubble-*`: an arrow falls into a bubble column, a snowball starts in one.
* `farmland-*`: farmland under an arrow, and with an item frame hanging into its top, turns to
  dirt.

Record with `conformance/recorder/record.sh conformance/data/scenarios/projectile-interactions`.
"""
import json
import os
import sys

args = [a for a in sys.argv[1:] if not a.startswith("--")]
out = args[0] if args else os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "..", "scenarios", "projectile-interactions")
os.makedirs(out, exist_ok=True)

STONE = "minecraft:stone"
written = []

BOX = {"min": [0, 0, 0], "max": [12, 7, 12]}
FLOOR = [{"min": [0, 0, 0], "max": [12, 0, 12], "state": STONE}]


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


def write(name, ticks, blocks, entities, actions=None, box=None, fills=None, settings=None):
    s = {"name": name, "ticks": ticks, "box": box or BOX, "fill": FLOOR if fills is None else fills}
    if settings:
        s["settings"] = settings
    s["blocks"] = blocks
    s["entities"] = entities
    s["actions"] = actions or []
    with open(os.path.join(out, name + ".json"), "w") as f:
        json.dump(s, f, indent=1)
        f.write("\n")
    written.append(name)


def power(pos, on, off=None):
    """A redstone block put at `pos` at tick `on` and taken away at tick `off`."""
    acts = [{"tick": on, "type": "set", "pos": list(pos), "state": "minecraft:redstone_block",
             "flags": 3}]
    if off is not None:
        acts.append({"tick": off, "type": "destroy", "pos": list(pos), "drop": False})
    return acts


def dispenser(pos, facing, item, count):
    return block(pos, "minecraft:dispenser[facing=%s,triggered=false]" % facing,
                 '{Items:[{Slot:0b,id:"minecraft:%s",count:%d}]}' % (item, count))


RAIL_EW = "minecraft:rail[shape=east_west,waterlogged=false]"
RAIL_NS = "minecraft:rail[shape=north_south,waterlogged=false]"
FIRE = "minecraft:fire[age=0,east=false,north=false,south=false,up=false,west=false]"

# --- fire -------------------------------------------------------------------------------------

ARROW_EAST = motion((1.5, 0.1, 0.0))

write("fire-arrow-tnt", 30,
      [block((3, 1, 3), FIRE), block((7, 1, 3), "minecraft:tnt[unstable=false]")],
      [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)])

write("fire-arrow-campfire", 30,
      [block((3, 1, 3), FIRE),
       block((7, 1, 3), "minecraft:campfire[facing=north,lit=false,signal_fire=false,"
                        "waterlogged=false]")],
      [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)])

write("fire-side-arrow-candle", 30,
      [block((4, 3, 3), "minecraft:oak_planks"), block((3, 3, 3), FIRE),
       block((3, 1, 3), "minecraft:candle[candles=4,lit=false,waterlogged=false]")],
      [entity("arrow", (3.5, 5.0, 3.5), motion((0.0, -0.8, 0.0)))])

write("fire-soul-fire-arrow-tnt", 30,
      [block((3, 0, 3), "minecraft:soul_sand"), block((3, 1, 3), "minecraft:soul_fire"),
       block((7, 1, 3), "minecraft:tnt[unstable=false]")],
      [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)])

write("fire-snowball-tnt", 30,
      [block((3, 1, 3), FIRE), block((7, 1, 3), "minecraft:tnt[unstable=false]")],
      [entity("snowball", (1.5, 1.4, 3.5), motion((1.2, 0.1, 0.0)))])

write("fire-arrow-water-tnt", 30,
      [block((3, 1, 3), FIRE), block((5, 1, 3), "minecraft:water[level=0]"),
       block((7, 1, 3), "minecraft:tnt[unstable=false]")],
      [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)])

write("fire-dispenser-arrow-tnt", 40,
      [dispenser((1, 1, 3), "east", "arrow", 2), block((3, 1, 3), FIRE), block((4, 1, 3), FIRE),
       block((6, 1, 3), "minecraft:tnt[unstable=false]")],
      [], power((1, 2, 3), 1, 3))

write("fire-dispenser-arrow-tnt-minecart", 40,
      [dispenser((1, 1, 3), "east", "arrow", 2), block((3, 1, 3), FIRE), block((4, 1, 3), FIRE),
       block((6, 1, 3), RAIL_EW)],
      [entity("tnt_minecart", (6.5, 1.0, 3.5))], power((1, 2, 3), 1, 3))

write("fire-dispenser-fire-charge-east", 40,
      [dispenser((1, 1, 3), "east", "fire_charge", 3), block((9, 1, 3), "minecraft:obsidian")],
      [], power((1, 2, 3), 1, 3) + power((1, 2, 3), 6, 8) + power((1, 2, 3), 11, 13))

write("fire-small-fireball-powder-snow", 30,
      [block((4, 1, 3), "minecraft:powder_snow"), block((8, 1, 3), "minecraft:obsidian")],
      [entity("small_fireball", (1.5, 1.4, 3.5),
              motion((0.5, 0.0, 0.0), ",acceleration_power:0.0d"))])

write("fire-arrow-powder-snow", 30,
      [block((3, 1, 3), FIRE), block((5, 1, 3), "minecraft:powder_snow"),
       block((8, 1, 3), "minecraft:tnt[unstable=false]")],
      [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)])

# --- minecarts --------------------------------------------------------------------------------


def cart_scenario(name, cart, projectiles, ticks=40, extra_blocks=(), cart_nbt=None, actions=None):
    write(name, ticks, [block((7, 1, 3), RAIL_EW)] + list(extra_blocks),
          [entity(cart, (7.5, 1.0, 3.5), cart_nbt)] + projectiles, actions)


cart_scenario("cart-arrow", "minecart", [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)])
cart_scenario("cart-arrow-twice", "minecart", [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)],
              actions=[{"tick": 3, "type": "summon",
                        "entity": entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)}])
cart_scenario("cart-arrow-burning", "minecart",
              [entity("arrow", (1.5, 1.3, 3.5), motion((1.5, 0.1, 0.0), ",Fire:200s"))])
cart_scenario("cart-arrow-crit", "minecart",
              [entity("arrow", (1.5, 1.3, 3.5), motion((1.5, 0.1, 0.0), ",crit:1b"))])
cart_scenario("cart-arrow-tnt", "tnt_minecart",
              [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)],
              actions=[{"tick": 3, "type": "summon",
                        "entity": entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)}])
cart_scenario("cart-arrow-burning-tnt", "tnt_minecart",
              [entity("arrow", (1.5, 1.3, 3.5), motion((1.5, 0.1, 0.0), ",Fire:200s"))])
cart_scenario("cart-fire-arrow-tnt", "tnt_minecart",
              [entity("arrow", (1.5, 1.3, 3.5), ARROW_EAST)], extra_blocks=[block((3, 1, 3), FIRE)])
cart_scenario("cart-snowball", "minecart",
              [entity("snowball", (1.5, 1.4, 3.5), motion((1.2, 0.1, 0.0)))])
cart_scenario("cart-snowball-burning-tnt", "tnt_minecart",
              [entity("snowball", (1.5, 1.4, 3.5), motion((1.2, 0.1, 0.0)))],
              extra_blocks=[block((3, 1, 3), FIRE)], ticks=60)
cart_scenario("cart-small-fireball", "minecart",
              [entity("small_fireball", (1.5, 1.4, 3.5),
                      motion((0.6, 0.0, 0.0), ",acceleration_power:0.0d"))])
cart_scenario("cart-small-fireball-tnt", "tnt_minecart",
              [entity("small_fireball", (1.5, 1.4, 3.5),
                      motion((0.6, 0.0, 0.0), ",acceleration_power:0.0d"))], ticks=60)
cart_scenario("cart-small-fireball-chest", "chest_minecart",
              [entity("small_fireball", (1.5, 1.4, 3.5),
                      motion((0.6, 0.0, 0.0), ",acceleration_power:0.0d"))],
              cart_nbt='{Items:[{Slot:0b,id:"minecraft:cobblestone",count:5},'
                       '{Slot:4b,id:"minecraft:redstone",count:2}]}')
cart_scenario("cart-large-fireball", "minecart",
              [entity("fireball", (1.5, 1.2, 3.5),
                      motion((0.6, 0.0, 0.0), ",acceleration_power:0.0d,ExplosionPower:1b"))])
cart_scenario("cart-wind-charge", "minecart",
              [entity("wind_charge", (1.5, 1.4, 3.5),
                      motion((0.6, 0.0, 0.0), ",acceleration_power:0.0d"))])

write("cart-rail-crossing", 50,
      [dispenser((2, 1, 6), "east", "arrow", 8), block((11, 1, 6), "minecraft:obsidian")]
      + [block((6, 1, z), RAIL_NS) for z in range(0, 13)],
      [entity("minecart", (6.5, 1.0, 0.5), motion((0.0, 0.0, 0.6)))],
      sum((power((2, 2, 6), t, t + 2) for t in range(2, 34, 4)), []))

# --- pistons ----------------------------------------------------------------------------------

ARROW_STICK_EAST = motion((1.0, 0.0, 0.0), ",NoGravity:1b")
PISTON_W = "minecraft:piston[extended=false,facing=west]"

write("piston-arrow-push", 40,
      [block((5, 1, 3), STONE), block((6, 1, 3), PISTON_W)],
      [entity("arrow", (2.5, 1.5, 3.5), ARROW_STICK_EAST)], power((7, 1, 3), 6, 20))

write("piston-arrow-slime-push", 40,
      [block((5, 2, 3), "minecraft:slime_block"),
       block((6, 2, 3), "minecraft:sticky_piston[extended=false,facing=west]")],
      [entity("arrow", (2.5, 2.5, 3.5), ARROW_STICK_EAST)],
      power((7, 2, 3), 6, 14))

write("piston-arrow-top-away", 40,
      [block((5, 1, 3), STONE), block((6, 1, 3), PISTON_W)],
      [entity("arrow", (5.5, 3.5, 3.5), motion((0.0, -0.8, 0.0)))], power((7, 1, 3), 6))

write("piston-arrow-top-up", 40,
      [block((5, 1, 3), "minecraft:piston[extended=false,facing=up]"), block((5, 2, 3), STONE)],
      [entity("arrow", (5.5, 4.5, 3.5), motion((0.0, -0.8, 0.0)))], power((5, 1, 2), 6))

write("piston-arrow-slime-launch", 50,
      [block((5, 1, 3), "minecraft:sticky_piston[extended=false,facing=up]"),
       block((5, 2, 3), "minecraft:slime_block")],
      [entity("arrow", (5.5, 4.5, 3.5), motion((0.0, -0.8, 0.0)))], power((5, 1, 2), 6, 9))

write("piston-arrow-flight", 40,
      [block((3, 1, 3), "minecraft:piston[extended=false,facing=east]"), block((4, 1, 3), STONE)],
      [entity("arrow", (5.5, 1.5, 2.6), motion((0.0, 0.0, 0.1), ",NoGravity:1b"))],
      power((2, 1, 3), 4))

write("piston-arrow-slime-flight", 40,
      [block((3, 2, 3), "minecraft:sticky_piston[extended=false,facing=east]"),
       block((4, 2, 3), "minecraft:slime_block")],
      [entity("arrow", (5.5, 2.5, 2.6), motion((0.0, 0.0, 0.1), ",NoGravity:1b"))],
      power((2, 2, 3), 4))

write("piston-flying-machine-arrow", 40,
      [block((3, 1, 0), STONE), block((-1, 2, 0), "minecraft:observer[facing=west,powered=false]"),
       block((0, 2, 0), "minecraft:slime_block"),
       block((1, 2, 0), "minecraft:sticky_piston[extended=false,facing=west]"),
       block((0, 1, 0), "minecraft:sticky_piston[extended=false,facing=east]"),
       block((1, 1, 0), "minecraft:slime_block"),
       block((2, 1, 0), "minecraft:observer[facing=east,powered=false]")],
      [entity("arrow", (0.5, 2.5, -1.5), motion((0.0, 0.0, 0.6), ",NoGravity:1b")),
       entity("arrow", (1.5, 1.5, 1.5), motion((0.0, 0.0, -0.6), ",NoGravity:1b"))],
      [{"tick": 8, "type": "destroy", "pos": [3, 1, 0], "drop": False}],
      box={"min": [-8, -3, -4], "max": [7, 6, 4]}, fills=[])

# --- bubble columns ---------------------------------------------------------------------------


def column(drag, bottom):
    blocks = [block((3, 1, 3), bottom)]
    for y in range(2, 5):
        blocks.append(block((3, y, 3), "minecraft:bubble_column[drag=%s]" % drag))
        for (x, z) in ((2, 3), (4, 3), (3, 2), (3, 4)):
            blocks.append(block((x, y, z), "minecraft:glass"))
    return blocks


write("bubble-arrow-up", 40, column("false", "minecraft:soul_sand"),
      [entity("arrow", (3.5, 7.0, 3.5), motion((0.0, -1.0, 0.0)))])
write("bubble-arrow-down", 40, column("true", "minecraft:magma_block"),
      [entity("arrow", (3.5, 7.0, 3.5), motion((0.0, -0.4, 0.0)))])
write("bubble-snowball-first-tick", 40, column("false", "minecraft:soul_sand"),
      [entity("snowball", (3.5, 3.2, 3.5), motion((0.0, 0.0, 0.0)))])
write("bubble-snowball-top", 40, column("true", "minecraft:magma_block"),
      [entity("snowball", (3.5, 6.0, 3.5), motion((0.0, -0.3, 0.0)))])

# --- farmland ---------------------------------------------------------------------------------

FARMLAND = "minecraft:farmland[moisture=0]"

write("farmland-arrow", 30, [block((3, 1, 3), FARMLAND)],
      [entity("arrow", (3.5, 3.0, 3.5), motion((0.0, -0.5, 0.0)))],
      [{"tick": 6, "type": "set", "pos": [3, 2, 3], "state": STONE, "flags": 3}])

write("farmland-arrow-path", 30, [block((3, 1, 3), "minecraft:dirt_path")],
      [entity("arrow", (3.5, 3.0, 3.5), motion((0.0, -0.5, 0.0)))],
      [{"tick": 6, "type": "set", "pos": [3, 2, 3], "state": STONE, "flags": 3}])

write("farmland-item-frame", 110, [block((3, 1, 3), FARMLAND), block((3, 2, 3), STONE)],
      [entity("item_frame", (3.5, 1.96875, 3.5),
              '{block_pos:[I;3,1,3],Facing:0b,Item:{id:"minecraft:stick",count:1}}')],
      [{"tick": 3, "type": "set", "pos": [3, 2, 3], "state": "minecraft:cobblestone",
        "flags": 3}])

if "--list" in sys.argv:
    for name in written:
        print(os.path.join(out, name + ".json"))
