#!/usr/bin/env python3
"""Adds random entities to the scenarios that conformance/fuzz/fuzz.py writes from the palette
`conformance/data/palettes/entity-leftovers.json` (powder snow, cobwebs, scaffolding, farmland, magma,
berries, campfires):

    conformance/fuzz/fuzz.py --palette conformance/data/palettes/entity-leftovers.json --count 40 --size 4x4x4 \\
                  --ticks 50 --seed 7 --out <dir>
    python3 conformance/data/palettes/entity_leftovers_fuzz.py <dir> 7

The scenarios of `conformance/data/scenarios/entity-leftovers-fuzz` are three such runs: seed 7 (60
scenarios, 4x4x4), seed 11 with `conformance/data/palettes/entity-leftovers-fire.json` (the same palette
with fire, soul fire, cactus and hoppers; 60 scenarios, 4x4x4) and seed 23 (60 scenarios, 5x5x5).

Every scenario of the directory gets items, falling blocks, primed TNT with a fuse that does not
run out, and minecarts, at random positions with random velocities, and a larger box. The result
is a function of the directory's content and the seed.
"""
import json
import os
import random
import sys

d, seed = sys.argv[1], int(sys.argv[2])
rng = random.Random(seed)


def motion(h, lo, hi):
    return [round(rng.uniform(-h, h), 2), round(rng.uniform(lo, hi), 2), round(rng.uniform(-h, h), 2)]


for name in sorted(os.listdir(d)):
    p = os.path.join(d, name)
    s = json.load(open(p))
    hi = s["box"]["max"]

    def pos():
        return [round(rng.uniform(0.3, hi[0] + 0.7), 2), round(rng.uniform(1.0, hi[1] + 3), 2),
                round(rng.uniform(0.3, hi[2] + 0.7), 2)]

    ents = []
    for _ in range(rng.randint(2, 5)):
        it = rng.choice(["sand", "stone", "stick", "diamond"])
        ents.append({"type": "minecraft:item", "pos": pos(),
                     "nbt": "{Item:{id:\"minecraft:%s\",count:%d},Motion:[%sd,%sd,%sd]}"
                            % (it, rng.randint(1, 40), *motion(0.4, -0.3, 0.5))})
    for _ in range(rng.randint(1, 2)):
        st = rng.choice(["sand", "gravel", "red_concrete_powder"])
        ents.append({"type": "minecraft:falling_block",
                     "pos": [rng.randint(0, hi[0]) + 0.5, round(rng.uniform(2.0, hi[1] + 3), 2),
                             rng.randint(0, hi[2]) + 0.5],
                     "nbt": "{BlockState:\"minecraft:%s\",Time:1,Motion:[%sd,%sd,%sd]}"
                            % (st, *motion(0.2, -0.3, 0.3))})
    for _ in range(rng.randint(1, 2)):
        ents.append({"type": "minecraft:tnt", "pos": pos(),
                     "nbt": "{fuse:200s,Motion:[%sd,%sd,%sd]}" % tuple(motion(0.4, -0.3, 0.5))})
    for _ in range(rng.randint(1, 2)):
        kind = rng.choice(["minecart", "minecart", "chest_minecart", "hopper_minecart"])
        ents.append({"type": "minecraft:" + kind, "pos": pos(),
                     "nbt": "{Motion:[%sd,%sd,%sd]}" % tuple(motion(0.3, -0.3, 0.3))})
    s["entities"] = ents
    s["box"] = {"min": [-1, 0, -1], "max": [hi[0] + 1, hi[1] + 4, hi[2] + 1]}
    os.remove(p)
    s["name"] = s["name"].replace("fuzz-", "fuzzents-", 1)
    with open(os.path.join(d, s["name"] + ".json"), "w") as f:
        json.dump(s, f, indent=1)
        f.write("\n")
