#!/usr/bin/env python3
"""Writes the scenarios of `conformance/data/scenarios/entity-leftovers`: what blocks do to the entities the
model moves (items, falling blocks, primed TNT, minecarts, experience orbs) beyond stopping them.

    python3 conformance/data/palettes/entity_leftovers_gen.py [outdir]

* `stream-*`: flowing water carries entities. The initial blocks of a scenario are placed without
  updates, so a stream that is written as the game would have made it (a source, then the levels
  1 to 7 it spreads into, between walls) stays as it is.
* `bubble-*`: bubble columns over soul sand (upwards) and magma (downwards), the item elevator.
* `fire-*`: fire and soul fire burn items and break minecarts.
* `cactus-*`: a cactus hurts minecarts and experience orbs.
* `snow-*`, `web-*`, `scaffold-*`: powder snow, cobwebs and scaffolding, whose shape or effect
  depends on the entity.
* `inert-*`: blocks that only hurt living entities (magma, campfire, sweet berries).
* `pushed-up-*`: farmland that turns to dirt under an entity (`Block.pushEntitiesUp`).
* `leaves-*`: an entity that leaves the chunks whose entities are ticked.
* `id-gap-*`: an entity that lives for less than a tick (an item that a dispenser throws into a
  hopper, an item of air) takes an entity id all the same, which the later entities show: the id
  of an entity seeds its generator and paces its checks.

Record with `conformance/recorder/record.sh conformance/data/scenarios/entity-leftovers`.
"""
import json
import os
import sys

out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "..", "scenarios", "entity-leftovers")
os.makedirs(out, exist_ok=True)

STONE = "minecraft:stone"
GLASS = "minecraft:glass"
FIRE = "minecraft:fire[age=0,east=false,north=false,south=false,up=false,west=false]"
SOUL_FIRE = "minecraft:soul_fire"
COLUMN_UP = "minecraft:bubble_column[drag=false]"
COLUMN_DOWN = "minecraft:bubble_column[drag=true]"
HOPPER = "minecraft:hopper[enabled=true,facing=down]"
RAIL = "minecraft:rail[shape=east_west,waterlogged=false]"
SNOW = "minecraft:powder_snow"
WEB = "minecraft:cobweb"


def water(level=0):
    return f"minecraft:water[level={level}]"


def scaffolding(bottom=False, distance=0):
    return "minecraft:scaffolding[bottom=%s,distance=%d,waterlogged=false]" % (
        "true" if bottom else "false", distance)


def fill(a, b, state):
    return {"min": list(a), "max": list(b), "state": state}


def block(pos, state, nbt=None):
    b = {"pos": list(pos), "state": state}
    if nbt:
        b["nbt"] = nbt
    return b


def item(pos, name="stone", count=1, extra=""):
    return {"type": "minecraft:item", "pos": list(pos),
            "nbt": "{Item:{id:\"minecraft:%s\",count:%d}%s}" % (name, count, extra)}


def entity(kind, pos, nbt=None):
    e = {"type": "minecraft:" + kind, "pos": list(pos)}
    if nbt:
        e["nbt"] = nbt
    return e


def tnt(pos, fuse=80, extra=""):
    return entity("tnt", pos, "{fuse:%ds%s}" % (fuse, extra))


def falling(pos, name="sand", extra=""):
    return entity("falling_block", pos, "{BlockState:{Name:\"minecraft:%s\"},Time:1%s}" % (name, extra))


def orb(pos, value=3):
    return entity("experience_orb", pos, "{Value:%ds}" % value)


def write(name, ticks, box, fills, blocks, entities, actions=None, settings=None):
    s = {"name": name, "ticks": ticks, "box": {"min": [0, 0, 0], "max": list(box)},
         "fill": fills, "blocks": blocks, "entities": entities}
    if actions:
        s["actions"] = actions
    if settings:
        s["settings"] = settings
    with open(os.path.join(out, name + ".json"), "w") as f:
        json.dump(s, f, indent=1)
        f.write("\n")


# --- streams -----------------------------------------------------------------------------------

def channel(floor=STONE, length=8, hopper_at=None, open_at=()):
    """A channel along x: a source at x = 1 and the levels 1 .. length - 1 after it, between walls,
    on a floor of `floor`, under a roof of glass that is left open above the cells `open_at`; a
    wall at the end. Returns (box, fills, blocks)."""
    fills = [fill((0, 0, 0), (length + 1, 1, 2), STONE),
             fill((1, 0, 1), (length, 0, 1), floor)]
    blocks = [block((1 + i, 1, 1), water(i)) for i in range(length)]
    blocks += [block((x, 2, 1), GLASS) for x in range(1, length + 1) if x not in open_at]
    if hopper_at is not None:
        blocks.append(block((hopper_at, 0, 1), HOPPER, "{TransferCooldown:0}"))
    return (length + 1, 3, 2), fills, blocks


for i in range(8):
    box, fills, blocks = channel()
    # the roof stays: the item starts inside the water of level i
    write("stream-item-level-%d" % i, 60, box, fills, blocks, [item((1.5 + i, 1.0, 1.5))])

for name, floor in [("ice", "minecraft:ice"), ("packed-ice", "minecraft:packed_ice"),
                    ("blue-ice", "minecraft:blue_ice"), ("slime", "minecraft:slime_block"),
                    ("soul-sand", "minecraft:soul_sand")]:
    box, fills, blocks = channel(floor)
    write("stream-item-over-%s" % name, 80, box, fills, blocks,
          [item((1.5, 1.0, 1.5)), item((3.3, 1.2, 1.4), "dirt", 5)])

for at in (4, 6, 8):
    box, fills, blocks = channel(hopper_at=at)
    write("stream-item-into-hopper-%d" % at, 80, box, fills, blocks,
          [item((1.5, 1.0, 1.5), "stone", 3), item((2.5, 1.0, 1.5), "dirt", 2)])

box, fills, blocks = channel("minecraft:ice", hopper_at=7)
write("stream-ice-hopper-many", 100, box, fills, blocks,
      [item((1.3 + 0.4 * k, 1.0, 1.4 + 0.05 * k), n, 1 + k)
       for k, n in enumerate(["stone", "dirt", "cobblestone", "diamond", "stick"])])

box, fills, blocks = channel()
write("stream-tnt", 60, box, fills, blocks, [tnt((2.5, 1.0, 1.5), 50)])
box, fills, blocks = channel(open_at=(3,))
write("stream-falling-block", 40, box, fills, blocks, [falling((3.5, 2.5, 1.5))])
box, fills, blocks = channel()
write("stream-minecart", 80, box, fills, blocks, [entity("minecart", (2.5, 1.0, 1.5))])
box, fills, blocks = channel()
write("stream-chest-minecart", 80, box, fills, blocks, [entity("chest_minecart", (4.5, 1.0, 1.5))])
box, fills, blocks = channel()
write("stream-items-merge", 80, box, fills, blocks,
      [item((1.5, 1.0, 1.5), "stone", 10), item((4.5, 1.0, 1.5), "stone", 20),
       item((7.5, 1.0, 1.5), "stone", 5)])

# a stream that falls over an edge: the falling water (level 8) pulls down
fills = [fill((0, 0, 0), (6, 0, 2), STONE), fill((0, 0, 0), (6, 5, 0), STONE),
         fill((0, 0, 2), (6, 5, 2), STONE), fill((0, 0, 1), (0, 5, 1), STONE),
         fill((6, 0, 1), (6, 5, 1), STONE), fill((1, 1, 1), (4, 3, 1), STONE)]
blocks = [block((1 + i, 4, 1), water(i)) for i in range(4)]
blocks += [block((5, y, 1), water(8)) for y in (4, 3, 2)]
blocks += [block((5, 1, 1), water(8))]
write("stream-waterfall-item", 80, (6, 6, 2), fills, blocks, [item((1.5, 4.0, 1.5)), item((5.5, 3.5, 1.5), "dirt")])
write("stream-waterfall-tnt", 60, (6, 6, 2), fills, blocks, [tnt((2.5, 4.0, 1.5), 55)])

# water that spreads over a floor from a source in a corner: the flow has two components
fills = [fill((0, 0, 0), (6, 0, 6), STONE), fill((0, 1, 0), (6, 2, 0), STONE),
         fill((0, 1, 6), (6, 2, 6), STONE), fill((0, 1, 0), (0, 2, 6), STONE),
         fill((6, 1, 0), (6, 2, 6), STONE)]
blocks = [block((1 + x, 1, 1 + z), water(x + z)) for x in range(5) for z in range(5) if x + z <= 7]
write("stream-diagonal-items", 80, (6, 3, 6), fills, blocks,
      [item((1.5, 1.0, 1.5)), item((2.3, 1.0, 3.6), "dirt"), item((4.5, 1.5, 2.2), "stick")])

# a channel that is dry at first: the source is placed later, and the water that spreads picks
# the items up and takes them to the hopper at the end
fills = [fill((0, 0, 0), (9, 0, 2), STONE), fill((0, 1, 0), (9, 1, 0), STONE),
         fill((0, 1, 2), (9, 1, 2), STONE), fill((0, 1, 1), (0, 1, 1), STONE),
         fill((9, 1, 1), (9, 1, 1), STONE)]
dry = [block((x, 2, 1), GLASS) for x in range(1, 9)]
dry += [block((8, 0, 1), HOPPER, "{TransferCooldown:0}")]
source = [{"tick": 3, "type": "set", "pos": [1, 1, 1], "state": water(0)}]
write("stream-dynamic-items", 120, (9, 3, 2), fills, dry,
      [item((3.5, 1.0, 1.5), "stone", 2), item((6.5, 1.0, 1.5), "dirt", 3)], source)
write("stream-dynamic-tnt-cart", 120, (9, 3, 2), fills, dry,
      [tnt((3.5, 1.0, 1.5), 200), entity("minecart", (6.5, 1.0, 1.5))], source)
# the source is taken away again: the stream runs dry under the items
write("stream-dynamic-dries", 120, (9, 3, 2), fills, dry,
      [item((2.5, 1.0, 1.5), "stone", 2), item((4.5, 1.0, 1.5), "dirt", 3)],
      source + [{"tick": 30, "type": "set", "pos": [1, 1, 1], "state": STONE}])

# --- bubble columns ----------------------------------------------------------------------------

def tube(base, column, height=5, top="air", basin=False):
    """A column of `height` cells over `base` at (2, 0, 2), in a tube of glass."""
    fills = [fill((0, 0, 0), (4, 0, 4), STONE), fill((1, 1, 1), (3, height, 3), GLASS),
             fill((2, 1, 2), (2, height, 2), column)]
    blocks = [block((2, 0, 2), base)]
    if top != "air":
        blocks.append(block((2, height + 1, 2), top))
    return (4, height + 3, 4), fills, blocks


SOUL, MAGMA = "minecraft:soul_sand", "minecraft:magma_block"

box, fills, blocks = tube(SOUL, COLUMN_UP)
write("bubble-up-item", 60, box, fills, blocks, [item((2.5, 1.0, 2.5))])
write("bubble-up-items", 80, box, fills, blocks,
      [item((2.4, 1.0, 2.5)), item((2.6, 2.5, 2.4), "dirt", 3), item((2.5, 4.2, 2.6), "stick")])
write("bubble-up-tnt", 60, box, fills, blocks, [tnt((2.5, 1.0, 2.5), 50)])
write("bubble-up-falling-block", 40, box, fills, blocks, [falling((2.5, 7.5, 2.5))])
write("bubble-up-minecart", 60, box, fills, blocks, [entity("minecart", (2.5, 1.0, 2.5))])
write("bubble-up-item-dropped-in", 60, box, fills, blocks, [item((2.5, 7.0, 2.5))])

box, fills, blocks = tube(MAGMA, COLUMN_DOWN)
write("bubble-down-item", 60, box, fills, blocks, [item((2.5, 5.5, 2.5))])
write("bubble-down-item-dropped-in", 60, box, fills, blocks, [item((2.5, 7.5, 2.5), "dirt")])
write("bubble-down-tnt", 60, box, fills, blocks, [tnt((2.5, 6.5, 2.5), 50)])
write("bubble-down-minecart", 60, box, fills, blocks, [entity("minecart", (2.5, 6.5, 2.5))])

box, fills, blocks = tube(SOUL, COLUMN_UP, top=water(0))
write("bubble-up-under-water", 60, box, fills, blocks, [item((2.5, 1.0, 2.5))])
box, fills, blocks = tube(SOUL, COLUMN_UP, top=STONE)
write("bubble-up-under-stone", 60, box, fills, blocks, [item((2.5, 1.0, 2.5)), tnt((2.5, 3.0, 2.5), 50)])
box, fills, blocks = tube(MAGMA, COLUMN_DOWN, top=water(0))
write("bubble-down-under-water", 60, box, fills, blocks, [item((2.5, 5.9, 2.5))])

# a column of water whose floor becomes soul sand, or magma: the bubble column forms under the
# entities in it
for name, base in (("soul-sand", SOUL), ("magma", MAGMA)):
    box, fills, blocks = tube(STONE, water(0))
    write("bubble-dynamic-%s" % name, 80, box, fills, blocks,
          [item((2.5, 1.0, 2.5)), item((2.5, 4.5, 2.5), "dirt", 2)],
          [{"tick": 5, "type": "set", "pos": [2, 0, 2], "state": base},
           {"tick": 50, "type": "set", "pos": [2, 0, 2], "state": STONE}])

# the item elevator: a stream brings the items to the foot of the column, which throws them out
# at the top
fills = [fill((0, 0, 0), (6, 7, 2), GLASS), fill((5, 1, 1), (5, 7, 1), COLUMN_UP)]
blocks = [block((5, 0, 1), SOUL)]
blocks += [block((1 + i, 1, 1), water(i)) for i in range(4)]
write("bubble-elevator", 120, (6, 12, 2), fills, blocks,
      [item((3.5, 1.0, 1.5), "stone", 2, ",Motion:[0.4d,0.0d,0.0d]"),
       item((4.5, 1.0, 1.5), "dirt", 7, ",Motion:[0.3d,0.0d,0.0d]")])

# --- fire --------------------------------------------------------------------------------------

def pit(state, floor=STONE):
    fills = [fill((0, 0, 0), (4, 0, 4), floor)]
    return (4, 5, 4), fills, [block((2, 1, 2), state)]


box, fills, blocks = pit(FIRE)
write("fire-item", 30, box, fills, blocks, [item((2.5, 1.0, 2.5))])
write("fire-item-falls-in", 40, box, fills, blocks, [item((2.5, 4.0, 2.5), "dirt", 3)])
write("fire-item-netherite", 30, box, fills, blocks, [item((2.5, 1.0, 2.5), "netherite_ingot")])
write("fire-item-passes", 40, box, fills, blocks, [item((0.5, 1.2, 2.5), "stick", 1, ",Motion:[0.45d,0.1d,0.0d]")])
write("fire-tnt", 40, box, fills, blocks, [tnt((2.5, 3.0, 2.5), 30)])
write("fire-minecart", 30, box, fills, blocks, [entity("minecart", (2.5, 1.0, 2.5))])
write("fire-chest-minecart", 30, box, fills, blocks,
      [entity("chest_minecart", (2.5, 1.0, 2.5),
              "{Items:[{Slot:0b,id:\"minecraft:stone\",count:3},{Slot:5b,id:\"minecraft:dirt\",count:1}]}")])
write("fire-tnt-minecart", 60, box, fills, blocks, [entity("tnt_minecart", (2.5, 1.0, 2.5))])
write("fire-falling-block", 30, box, fills, blocks, [falling((2.5, 4.0, 2.5))])
box, fills, blocks = pit(SOUL_FIRE, "minecraft:soul_sand")
write("fire-soul-item", 30, box, fills, blocks, [item((2.5, 1.0, 2.5))])
write("fire-soul-minecart", 30, box, fills, blocks, [entity("minecart", (2.5, 1.0, 2.5))])

# an item that burns falls into powder snow and melts it; one that burns falls into water
box, fills, blocks = pit(SNOW)
write("fire-burning-item-in-snow", 40, box, fills, blocks, [item((2.5, 3.0, 2.5), "stone", 1, ",Fire:200s")])
fills = [fill((0, 0, 0), (4, 1, 4), STONE)]
write("fire-burning-item-in-water", 40, (4, 5, 4), fills, [block((2, 1, 2), water(0))],
      [item((2.5, 3.0, 2.5), "stone", 1, ",Fire:200s")])
write("fire-burning-item", 70, (4, 5, 4), [fill((0, 0, 0), (4, 0, 4), STONE)], [],
      [item((2.5, 1.0, 2.5), "stone", 1, ",Fire:200s")])

# --- cactus ------------------------------------------------------------------------------------

def cactus():
    fills = [fill((0, 0, 0), (4, 0, 4), "minecraft:sand")]
    return (4, 6, 4), fills, [block((2, 1, 2), "minecraft:cactus[age=0]")]


box, fills, blocks = cactus()
write("cactus-minecart", 40, box, fills, blocks, [entity("minecart", (2.5, 3.0, 2.5))])
write("cactus-chest-minecart", 40, box, fills, blocks,
      [entity("chest_minecart", (2.5, 3.0, 2.5),
              "{Items:[{Slot:1b,id:\"minecraft:stone\",count:2}]}")])
write("cactus-tnt-minecart", 40, box, fills, blocks, [entity("tnt_minecart", (2.5, 3.0, 2.5))])
write("cactus-hopper-minecart", 40, box, fills, blocks, [entity("hopper_minecart", (2.5, 3.0, 2.5))])
write("cactus-orb", 40, box, fills, blocks, [orb((2.5, 3.0, 2.5))])
write("cactus-item-and-tnt", 40, box, fills, blocks, [item((2.5, 3.0, 2.5)), tnt((2.4, 4.0, 2.5), 30)])
write("cactus-minecart-side", 40, box, fills, blocks,
      [entity("minecart", (0.6, 1.0, 2.5), "{Motion:[0.3d,0.0d,0.0d]}")])

# --- powder snow, cobweb, scaffolding ----------------------------------------------------------

def slab(state, height=1, floor=STONE, size=4):
    fills = [fill((0, 0, 0), (size, 0, size), floor), fill((1, 1, 1), (size - 1, height, size - 1), state)]
    return (size, height + 8, size), fills, []


box, fills, blocks = slab(SNOW, 2)
write("snow-item-high-fall", 60, box, fills, blocks, [item((2.5, 8.5, 2.5))])
write("snow-tnt-high-fall", 60, box, fills, blocks, [tnt((2.5, 8.0, 2.5), 55)])
write("snow-minecart-high-fall", 60, box, fills, blocks, [entity("minecart", (2.5, 8.0, 2.5))])
write("snow-tnt-minecart-high-fall", 60, box, fills, blocks, [entity("tnt_minecart", (2.5, 8.0, 2.5))])
write("snow-items-sideways", 60, box, fills, blocks,
      [item((0.5, 1.5, 2.5), "stone", 1, ",Motion:[0.3d,0.0d,0.0d]"),
       item((2.5, 2.5, 0.4), "dirt", 1, ",Motion:[0.0d,0.2d,0.25d]")])
write("snow-tnt-sideways", 60, box, fills, blocks, [tnt((0.5, 1.5, 2.5), 50, ",Motion:[0.3d,0.2d,0.0d]")])
write("snow-orb", 40, box, fills, blocks, [orb((2.5, 5.0, 2.5))])
write("snow-falling-block-high-fall", 60, box, fills, blocks,
      [falling((2.5, 9.6, 2.5)), falling((1.5, 9.0, 3.5), "gravel", ",Motion:[0.05d,-0.6d,-0.03d]")])

box, fills, blocks = slab(WEB, 2)
write("web-item", 60, box, fills, blocks, [item((2.5, 5.0, 2.5))])
write("web-item-sideways", 60, box, fills, blocks, [item((0.5, 1.5, 2.5), "stone", 1, ",Motion:[0.3d,0.2d,0.0d]")])
write("web-tnt-sideways", 60, box, fills, blocks, [tnt((0.5, 1.5, 2.5), 50, ",Motion:[0.3d,0.2d,0.0d]")])
write("web-falling-block", 60, box, fills, blocks, [falling((2.5, 5.0, 2.5))])
write("web-chest-minecart", 60, box, fills, blocks, [entity("chest_minecart", (2.5, 5.0, 2.5))])
write("web-tnt-minecart", 60, box, fills, blocks, [entity("tnt_minecart", (2.5, 7.0, 2.5))])

# a minecart on rails that runs through a cobweb standing on the rail's neighbour
fills = [fill((0, 0, 0), (8, 0, 2), STONE), fill((1, 1, 1), (7, 1, 1), RAIL)]
write("web-over-rail", 80, (8, 3, 2), fills, [block((4, 2, 1), WEB), block((5, 2, 1), SNOW)],
      [entity("minecart", (1.5, 1.0625, 1.5), "{Motion:[0.35d,0.0d,0.0d]}")])

box, fills, blocks = slab(scaffolding(), 2)
write("scaffold-item-lands", 40, box, fills, blocks, [item((2.5, 5.0, 2.5))])
write("scaffold-item-inside", 40, box, fills, blocks, [item((2.5, 2.3, 2.5)), item((1.5, 1.0, 3.5), "dirt")])
write("scaffold-item-from-side", 40, box, fills, blocks,
      [item((0.5, 2.5, 2.5), "stone", 1, ",Motion:[0.3d,0.1d,0.0d]")])
write("scaffold-falling-block", 40, box, fills, blocks, [falling((2.5, 5.0, 2.5))])
write("scaffold-minecart-lands", 40, box, fills, blocks, [entity("minecart", (2.5, 5.0, 2.5))])
write("scaffold-minecart-inside", 40, box, fills, blocks, [entity("minecart", (2.5, 2.2, 2.5))])
write("scaffold-orb-lands", 40, box, fills, blocks, [orb((2.5, 5.0, 2.5))])
# a scaffolding that hangs over nothing has a floor for an entity inside it
fills = [fill((0, 0, 0), (4, 0, 4), STONE)]
blocks = [block((2, 3, 2), scaffolding(True, 3)), block((2, 4, 2), scaffolding(False, 3))]
write("scaffold-unstable-bottom", 40, (4, 8, 4), fills, blocks,
      [item((2.5, 3.5, 2.5)), item((2.5, 4.5, 2.5), "dirt"), item((2.5, 7.0, 2.5), "stick")])

# --- blocks that only hurt living entities -----------------------------------------------------

for name, state, floor in [
        ("magma", "minecraft:magma_block", STONE),
        ("campfire", "minecraft:campfire[facing=north,lit=true,signal_fire=false,waterlogged=false]", STONE),
        ("soul-campfire", "minecraft:soul_campfire[facing=north,lit=true,signal_fire=false,waterlogged=false]", STONE),
        ("berries", "minecraft:sweet_berry_bush[age=3]", "minecraft:grass_block[snowy=false]")]:
    box, fills, blocks = pit(state, floor)
    write("inert-%s-item" % name, 30, box, fills, blocks, [item((2.5, 3.0, 2.5))])
    write("inert-%s-minecart" % name, 30, box, fills, blocks, [entity("minecart", (2.5, 3.0, 2.5))])
    write("inert-%s-tnt" % name, 30, box, fills, blocks, [tnt((2.5, 3.0, 2.5), 25)])

# --- pushEntitiesUp ----------------------------------------------------------------------------

fills = [fill((0, 0, 0), (6, 0, 2), STONE)]
blocks = [block((1, 1, 1), "minecraft:farmland[moisture=0]"), block((3, 1, 1), "minecraft:farmland[moisture=0]"),
          block((5, 1, 1), "minecraft:dirt_path")]
stone_above = [{"tick": 5, "type": "set", "pos": [x, 2, 1], "state": STONE} for x in (1, 3, 5)]
write("pushed-up-tnt-cart-orb", 20, (6, 4, 2), fills, blocks,
      [tnt((1.5, 1.9375, 1.5), 60), entity("minecart", (3.5, 1.9375, 1.5)), item((5.5, 1.9375, 1.5), "dirt")],
      stone_above)
# items at the edge of the farmland, whose box reaches over it only in part
write("pushed-up-item-at-edge", 20, (6, 4, 2), fills, blocks,
      [item((1.9, 1.9375, 1.5)), item((3.1, 1.9375, 1.9), "dirt"), falling((5.5, 3.0, 1.5))],
      [{"tick": 3, "type": "set", "pos": [x, 2, 1], "state": STONE} for x in (1, 3)])

# --- leaving the ticking chunks ----------------------------------------------------------------

fills = [fill((0, 0, 0), (4, 0, 4), STONE)]
write("leaves-chunks-east", 30, (4, 12, 4), fills, [],
      [item((240.5, 11.0, 0.5), "cobblestone", 1, ",Motion:[3.0d,0.0d,0.0d],NoGravity:1b")])
write("leaves-chunks-north-tnt", 30, (4, 12, 4), fills, [],
      [tnt((2.5, 40.0, -120.5), 80, ",Motion:[0.0d,0.0d,-2.0d]")])
write("leaves-chunks-west-falling", 30, (4, 12, 4), fills, [],
      [falling((-120.5, 60.0, 2.5), "sand", ",Motion:[-2.5d,0.0d,0.0d]")])

# --- entities that live for less than a tick ---------------------------------------------------

DISPENSER = "minecraft:dispenser[facing=%s,triggered=false]"
STONES = "{Items:[{Slot:0b,id:\"minecraft:stone\",count:5}]}"
DIRT = "{Items:[{Slot:4b,id:\"minecraft:dirt\",count:5}]}"


def pulse(pos, on, off):
    return [{"tick": on, "type": "set", "pos": list(pos), "state": "minecraft:redstone_block"},
            {"tick": off, "type": "destroy", "pos": list(pos)}]


# a dispenser throws items down at the hopper two blocks under it, which takes each of them in
# before the tick is over; a second dispenser throws items into the open
fills = [fill((0, 0, 0), (6, 0, 4), STONE)]
blocks = [block((1, 1, 2), HOPPER, "{TransferCooldown:0}"), block((1, 3, 2), DISPENSER % "down", STONES),
          block((4, 2, 2), DISPENSER % "east", DIRT), block((4, 1, 2), STONE)]
actions = sorted(pulse((1, 4, 2), 2, 4) + pulse((4, 3, 2), 9, 11) + pulse((1, 4, 2), 14, 16)
                 + pulse((4, 3, 2), 21, 23), key=lambda a: a["tick"])
write("id-gap-dispenser-hopper", 50, (6, 5, 4), fills, blocks, [item((3.5, 1.0, 0.5), "stick")], actions)

# the same with an item on the hopper from the start, and falling sand made after the gap
blocks2 = blocks + [block((5, 3, 0), "minecraft:glass")]
actions2 = sorted(pulse((1, 4, 2), 2, 4) + pulse((1, 4, 2), 8, 10)
                  + [{"tick": 13, "type": "set", "pos": [5, 4, 0], "state": "minecraft:sand"},
                     {"tick": 15, "type": "destroy", "pos": [5, 3, 0]}]
                  + pulse((4, 3, 2), 20, 22), key=lambda a: a["tick"])
write("id-gap-then-falling-block", 50, (6, 5, 4), fills, blocks2,
      [item((1.5, 1.8, 2.5), "cobblestone", 2)], actions2)

# items of air among the entities of the setup, and one that is summoned later
fills = [fill((0, 0, 0), (4, 0, 4), STONE)]
write("id-gap-air-items", 40, (4, 3, 4), fills, [],
      [item((0.5, 1.5, 0.5), "air"), item((1.5, 1.5, 1.5), "dirt"), item((2.5, 2.0, 2.5), "air"),
       tnt((3.5, 1.0, 3.5), 80), item((2.5, 1.5, 0.5), "stone", 2)],
      [{"tick": 6, "type": "summon", "entity": item((0.5, 2.0, 3.5), "stick")}])

print(len(os.listdir(out)), "scenarios in", out)
