"""Regression checks using one real server process. Run with Python 3.11+ and JDK 25."""

import json
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from experiment import Experiment, Protocol
from judge import evaluate
from model import Box, Build
from server import default_cache, prepare, record
from verify import Runner, write_json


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

            station = json.loads((HERE / "examples/quartz-3x3.json").read_bytes())
            station["blocks"].extend([
                {"pos": [6, 7, 3], "state": "minecraft:barrel", "inventory": [
                    {"slot": 0, "item": "minecraft:stone", "count": 64}]},
                {"pos": [6, 8, 3], "state": "minecraft:detector_rail"}])
            station["entities"] = [{"type": "minecraft:minecart", "pos": [6.5, 8.0625, 3.5],
                                    "data": {"Air": 300, "OnGround": True, "PortalCooldown": 0}}]
            cart = Experiment(Build(station), Protocol(1, 65, 40), fixed.cavity)
            enqueue("cart-stock", cart.scenario("cart-stock"))
            # Minecart width in vanilla is 0.98F. Centre one at an exact integer face,
            # then move it across that face by a sliver or a significant amount.
            edge = 4 - 0.9800000190734863 / 2
            boundary = deepcopy(station)
            boundary["entities"] = [
                {"type": "minecraft:minecart", "pos": [6.5, y, z]}
                for y, z in ((15, edge), (18, edge + 1e-8), (21, edge + 1e-5),
                             (24, -edge - 1e-8), (27, -edge - 0.25))]
            boundary["entities"].append({"type": "minecraft:dragon_fireball", "pos": [6.5, 30, 3.75]})
            border = Experiment(Build(boundary), Protocol(1, 2, 1))
            enqueue("entity-faces", border.scenario("entity-faces"))
            for material in ("poplar", "oak", "polished_blackstone"):
                button = deepcopy(station)
                port = next(b for b in button["blocks"] if b["pos"] == button["input"])
                port["state"] = f"minecraft:{material}_button[face=floor,powered=false]"
                enqueue(material, Experiment(Build(button), Protocol(1, 5, 2)).scenario(material))
            # A real player visits an open passage, then leaves before the door cycles again.
            visited = Experiment(fixed.build, Protocol(1, 65, 40), fixed.cavity, idle="opposite",
                                 resume=True, wait_ticks=200, visit_sources=[(10, 10, 3)])
            enqueue("visitor", visited.scenario("visitor"))
            walking = cart.scenario("footstep")
            walking["blocks"].extend([{"pos": [7, 7, 3], "state": "minecraft:sculk_sensor"},
                                      {"pos": [7, 7, 2], "state": "minecraft:quartz_block"}])
            walking["actions"] = [{"tick": 5, "type": "visit", "pos": [7, 8, 2]}, {"tick": 30, "type": "leave"}]
            walking["ticks"] = 32
            enqueue("footstep", walking)
            shelf = deepcopy(station)
            shelf["blocks"][-2].update(state="minecraft:chiseled_bookshelf", inventory=[
                {"slot": 0, "item": "minecraft:stone"}])
            enqueue("shelf-stone", Experiment(Build(shelf), Protocol(1, 5, 2)).scenario("shelf-stone"))
            cargo = deepcopy(station)
            cargo["blocks"][-2].update(state="minecraft:blue_shulker_box")
            cargo["entities"][0].update(type="minecraft:hopper_minecart", inventory=[
                {"slot": 4, "item": "minecraft:stone", "count": 2}])
            del cargo["entities"][0]["data"]
            cargo["entities"][0]["nbt"] = "{Air:273s,OnGround:1b,PortalCooldown:0}"
            cargo["entities"].extend([
                {"type": "minecraft:minecart", "pos": [4.5, 8, 3.5], "data": {"Passengers": [
                    {"id": "minecraft:cow", "Health": 8.0, "Age": -1200, "Invulnerable": False}]}},
                {"type": "minecraft:item", "pos": [3.5, 8, 3.5], "nbt": '{Item:{id:"minecraft:quartz",count:1},Age:5s}'}])
            runner = Runner(default_cache(), folder, False)
            decoded = runner.initial_data(cargo)
            cargo_test = Experiment(Build(cargo, decoded), Protocol(1, 5, 2))
            enqueue("native-contents", cargo_test.scenario("native-contents"))
            cargo["entities"][0]["inventory"][0]["slot"] = 5
            enqueue("bad-cart-slot", Experiment(Build(cargo, decoded), Protocol(1, 5, 2)).scenario("bad-cart-slot"))
            cargo["entities"] = [{"type": "minecraft:minecart", "pos": [6.5, 8, 3.5],
                                  "data": {"Item": {"id": "minecraft:stone"}}}]
            enqueue("unused-stack", Experiment(Build(cargo), Protocol(1, 5, 2)).scenario("unused-stack"))
            station["blocks"][-2]["inventory"][0]["count"] = 65
            bad = Experiment(Build(station), Protocol(1, 5, 2), fixed.cavity)
            enqueue("oversized-stack", bad.scenario("oversized-stack"))
            station["blocks"][-2]["inventory"] = []
            station["entities"][0]["type"] = "minecraft:cow"
            for label, disabled in (("mob", False), ("mob-control", True)):
                ex = Experiment(Build(station), Protocol(1, 5, 2), fixed.cavity, disable_mob_ai=disabled)
                enqueue(label, ex.scenario(label))

            # Keep the upstream seed's observer in the frame but correct its
            # panel material, so the open-frame check is reached on the server.
            seed = json.loads((HERE / "examples/bench-seed.json").read_bytes())
            for block in seed["blocks"]:
                if block["state"] == "minecraft:stone":
                    block["state"] = "minecraft:quartz_block"
            bad_frame = Experiment(Build(seed), Protocol(1, 65, 40))
            enqueue("bad-frame", bad_frame.scenario("bad-frame"))
            errors = record(prepare(default_cache().resolve()), jobs, folder)
            for name, reason in (("oversized-stack", "invalid inventory stack"), ("bad-cart-slot", "invalid inventory stack"),
                                 ("unused-stack", "did not load the requested Item"),
                                 ("polished_blackstone", "wooden button"),
                                 ("shelf-stone", "cannot be inserted")):
                self.assertIn(reason, errors[folder / f"{name}.scenario.json"])
            self.assertEqual(len(errors), 5, errors)
            for material in ("poplar", "oak"):
                self.assertTrue(trace(material)["frames"][0]["inputSupported"])
            footstep = trace("footstep")["frames"]
            self.assertIn("sculk_sensor_phase=inactive", footstep[0]["blocks"]["7,7,3"])
            self.assertTrue(any("sculk_sensor_phase=active" in f["blocks"].get("7,7,3", "")
                                for f in footstep[5:30]))
            visit = trace("visitor")
            self.assertTrue(evaluate(visited, visit)["passed"])
            self.assertFalse(any(e["type"] == "minecraft:player" for f in visit["frames"] for e in f["entities"]))
            native = trace("native-contents")["frames"][0]
            self.assertNotIn("initialObservations", native)
            entities = {e["type"]: e["nbt"]["c"] for e in native["entities"]}
            self.assertEqual(entities["minecraft:hopper_minecart"]["Air"], {"s": 273})
            self.assertEqual(entities["minecraft:hopper_minecart"]["Items"][0]["c"]["count"], 2)
            self.assertEqual(entities["minecraft:item"]["Item"]["c"]["id"], "minecraft:quartz")
            self.assertIn("minecraft:cow", entities)
            self.assertEqual(entities["minecraft:cow"]["Age"], -1200)
            self.assertEqual(entities["minecraft:cow"]["Health"], {"f": "41000000"})
            self.assertEqual(native["blockEntities"]["6,7,3"]["nbt"]["c"]["Items"][0]["c"]["count"], 64)
            self.assertTrue(evaluate(cart, trace("cart-stock"))["passed"])
            poses = {e["bounds"][1]: e for e in trace("entity-faces")["frames"][0]["entities"]}
            self.assertEqual(poses[15]["bounds"][5], 4)
            self.assertGreater(poses[18]["bounds"][5], 4)
            self.assertLess(poses[24]["bounds"][2], -4)
            for y, z_min, z_max in ((15, 3, 3), (18, 3, 3), (21, 3, 4),
                                    (24, -4, -4), (27, -5, -4), (30, 3, 4)):
                self.assertEqual(poses[y]["hitboxCells"][2::3], [z_min, z_max])
            self.assertFalse(poses[30]["blocksBuilding"])
            self.assertTrue(any(f["entityMotions"] for f in trace("entity-faces")["frames"][1:]))
            for name, enabled in (("mob", True), ("mob-control", False)):
                cow = next(e for e in trace(name)["frames"][0]["entities"] if e["type"] == "minecraft:cow")
                self.assertIs(cow["mobAI"], enabled)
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
            # Only the intermediate pose crosses the outer face. Both tick endpoints fit.
            transit = trace("static-honey")
            tick = fixed.phases[1][1] + 1
            transit["frames"][tick]["entityMotions"] = [
                {"type": "minecraft:dragon_fireball", "bounds": [6, 8, 3.25, 7, 9, 4.25],
                 "hitboxCells": [6, 8, 3, 6, 8, 4]}]
            failed = evaluate(fixed, transit)
            self.assertEqual((failed["tick"], failed["failure"]["rule"]), (tick, "entity_hitbox_outside"))
            self.assertEqual(failed["failure"]["required_box"]["max"], (14, 14, 4))
            hidden = {"type": "minecraft:armor_stand", "bounds": [10.1, 10, 3.1, 10.9, 11, 3.9],
                      "invisible": True, "blocksBuilding": True, "hitboxCells": [10, 10, 3, 10, 10, 3],
                      "collidesWithPlayer": False}
            observed = trace("static-honey")
            _, opening, stable = fixed.phases[1]
            observed["frames"][opening]["entities"].append(hidden)
            self.assertTrue(evaluate(fixed, observed)["passed"])
            observed["frames"][stable]["entities"].append(hidden)
            self.assertTrue(evaluate(fixed, observed)["passed"])
            observed["frames"][stable]["entities"] = [dict(hidden, collidesWithPlayer=True)]
            self.assertEqual(evaluate(fixed, observed)["failure"]["last_mismatch"]["rule"], "player_collision")
            observed["frames"][stable]["entities"] = [dict(hidden, invisible=False)]
            self.assertEqual(evaluate(fixed, observed)["failure"]["last_mismatch"]["rule"], "visible_entity")

            idle = Experiment(fixed.build, Protocol(1, 5, 3), fixed.cavity, idle=True)
            frames = deepcopy(observed["frames"][:idle.phases[-1][2] + 1])
            frames[10]["blocks"]["10,10,3"] = "minecraft:air"
            frames[11]["blocks"]["10,10,3"] = "minecraft:quartz_block"
            changed = evaluate(idle, {"version": observed["version"], "frames": frames})
            self.assertEqual((changed["tick"], changed["failure"]["rule"]), (10, "idle_changed"))
            failure = evaluate(bad_frame, trace("bad-frame"))
            self.assertFalse(failure["passed"])
            self.assertEqual(failure["failure"]["last_mismatch"]["rule"], "open_frame")


if __name__ == "__main__":
    unittest.main()
