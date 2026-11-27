"""Regression checks using one real server process. Run with Python 3.11+ and JDK 25."""

import json
from pathlib import Path
import tempfile
import unittest

from experiment import Experiment, Protocol
from judge import evaluate
from model import Box, Build
from server import default_cache, prepare, record
from verify import write_json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


class Vanilla(unittest.TestCase):
    def test_containment_and_legacy_recorder(self):
        with tempfile.TemporaryDirectory(prefix="redstone-live-checks-") as temp:
            folder = Path(temp)
            jobs = []

            def enqueue(name, scenario):
                source = folder / f"{name}.scenario.json"
                write_json(source, scenario)
                jobs.append((source, folder / f"{name}.trace.json"))

            def trace(name):
                return json.loads((folder / f"{name}.trace.json").read_bytes())

            legacy = ROOT / "tests/scenarios/lever/lever-lamp.json"
            jobs.append((legacy, folder / "legacy.trace.json"))
            for material in ("slime_block", "honey_block"):
                # One sticky block moves east. At depth one it grabs the
                # surrounding solid wall. The roomy cavity supplies clearance.
                b = Build({"input": [-1, 5, 0], "blocks": [
                    {"pos": [0, 4, 0], "state": "minecraft:sticky_piston[facing=east]"},
                    {"pos": [1, 4, 0], "state": "minecraft:" + material},
                    {"pos": [-1, 4, 0], "state": "minecraft:stone"},
                    {"pos": [-1, 5, 0], "state": "minecraft:lever[face=floor,powered=false]"}]})
                for label, box in (("tight", Box((-1, 3, 0), (3, 5, 0))),
                                   ("room", Box((-1, 3, -1), (3, 5, 1)))):
                    name = f"{material}-{label}"
                    enqueue(name, Experiment(b, Protocol(1, 5, 5), box).scenario(name))
            # A lever on the horizontal piston itself loses support on extension.
            # The slime is spat out and the moving block entity finishes in the same tick.
            fast = Build({"input": [0, 5, 0], "blocks": [
                {"pos": [0, 4, 0], "state": "minecraft:sticky_piston[facing=east]"},
                {"pos": [1, 4, 0], "state": "minecraft:slime_block"},
                {"pos": [0, 5, 0], "state": "minecraft:lever[face=floor,powered=false]"}]})
            enqueue("same-tick", Experiment(fast, Protocol(1, 5, 5)).scenario("same-tick"))

            quartz = json.loads((HERE / "examples/quartz-3x3.json").read_bytes())
            quartz["blocks"].append({"pos": [6, 7, 3], "state": "minecraft:honey_block"})
            fixed = Experiment(Build(quartz), Protocol(2, 65, 40), Box((6, 7, 3), (14, 14, 3)))
            enqueue("static-honey", fixed.scenario("static-honey"))

            # Keep the upstream seed's observer in the frame but correct its
            # panel material, so the open-frame check is reached on the server.
            seed = json.loads((HERE / "examples/bench-seed.json").read_bytes())
            for block in seed["blocks"]:
                if block["state"] == "minecraft:stone":
                    block["state"] = "minecraft:quartz_block"
            bad_frame = Experiment(Build(seed), Protocol(1, 65, 40))
            enqueue("bad-frame", bad_frame.scenario("bad-frame"))
            self.assertEqual(record(prepare(default_cache().resolve()), jobs, folder), {})
            expected = ROOT / "tests/traces/lever/lever-lamp.trace.json"
            self.assertEqual(trace("legacy"), json.loads(expected.read_bytes()))
            for material in ("slime_block", "honey_block"):
                for label in ("tight", "room"):
                    with self.subTest(material=material, cavity=label):
                        observed = {(tuple(m["from"]), tuple(m["to"])) for f in trace(f"{material}-{label}")["frames"]
                                    for m in f["pistonMotions"] if m.get("state") == "minecraft:" + material}
                        if label == "tight":
                            self.assertEqual(observed, set())
                        else:
                            self.assertEqual(observed, {((1, 4, 0), (2, 4, 0)), ((2, 4, 0), (1, 4, 0))})
            f = trace("same-tick")["frames"][11]
            self.assertEqual(f["blocks"]["2,4,0"], "minecraft:slime_block")
            self.assertNotIn("2,4,0", f["blockEntities"])
            self.assertIn({"from": [1, 4, 0], "to": [2, 4, 0], "state": "minecraft:slime_block"}, f["pistonMotions"])
            positive = evaluate(fixed, trace("static-honey"))
            self.assertTrue(positive["passed"], positive)
            self.assertEqual(positive["candidate_box"]["dimensions"], (9, 8, 1))
            self.assertEqual(positive["moving_slime_honey"], [])
            failure = evaluate(bad_frame, trace("bad-frame"))
            self.assertFalse(failure["passed"])
            self.assertEqual(failure["failure"]["last_mismatch"]["rule"], "open_frame")


if __name__ == "__main__":
    unittest.main()
