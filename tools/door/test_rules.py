import json
from pathlib import Path
import unittest

from experiment import Experiment, Protocol
from judge import (clearance, evaluate, first_difference, hitbox_corners,
                   measure_layout, outside_passage_corners, outside_vibrations, requirements)
from model import AIR, QUARTZ, Box, Build, Doorway, RecorderLimit
from reuse import Reuse, held_items, item_counts, repeated_loss
from verify import candidates, placement_error, verify


EXAMPLE = Path(__file__).with_name("examples") / "quartz-3x3.json"


class Rules(unittest.TestCase):
    def setUp(self):
        self.data = json.loads(EXAMPLE.read_bytes())
        self.build = Build(self.data)
        self.ex = Experiment(self.build, Protocol(1, 3, 2))
        self.door = self.build.door

    def test_poplar_button_is_a_wooden_input(self):
        port = next(block for block in self.data["blocks"] if block["pos"] == self.data["input"])
        port["state"] = "minecraft:poplar_button[face=floor,facing=east,powered=false]"
        self.assertEqual(Build(self.data).device, "minecraft:poplar_button")
        port["state"] = "minecraft:stone_pressure_plate"
        with self.assertRaisesRegex(ValueError, "wooden button"):
            Build(self.data)

    def test_twelve_neighbors_in_all_four_orientations(self):
        for front in ("north", "south", "east", "west"):
            d = Doorway((8, 10, -4), front)
            self.assertEqual(len(set(d.frame())), 12)
            self.assertTrue(all(d.in_wall(p) for p in d.frame(3)))
            self.assertFalse(d.in_wall(d.cell(-1, -1)))
            self.assertTrue(all(d.local(p)[2] == 1 for p in d.panel(1)))

    def test_observer_and_display_omission_in_open_frame(self):
        expected = requirements(self.ex, "open")
        world = {p: s for p, s, _ in expected}
        p = self.door.cell(-1, 2)
        for wrong in ("minecraft:observer[facing=east,powered=false]", AIR):
            world[p] = wrong
            self.assertEqual(first_difference(world, expected),
                             {"rule": "open_frame", "pos": p, "expected": QUARTZ, "actual": wrong})
        world[p] = QUARTZ
        self.assertIsNone(first_difference(world, expected))

    def test_closed_front_only_and_open_both_sides(self):
        rear, front = self.door.cell(1, 1, -1), self.door.cell(1, 1, 1)
        for state in ("closed", "open"):
            expected = requirements(self.ex, state)
            world = {p: s for p, s, _ in expected}
            world[rear] = "minecraft:observer"
            if state == "closed":
                self.assertIsNone(first_difference(world, expected))
            else:
                self.assertEqual(first_difference(world, expected)["pos"], rear)
            world[rear], world[front] = AIR, "minecraft:redstone_wire"
            self.assertEqual(first_difference(world, expected)["pos"], front)

    def test_figure_one_ignores_floor_and_input(self):
        # Nine wide, five high and one deep. The omitted bottom frame is y=-1.
        active = {(0, 0, 0), (8, 0, 0), (4, 4, 0)}
        pistons = {(p, "minecraft:sticky_piston[facing=down]") for p in active}
        pistons.add(((4, 3, 0), "minecraft:piston_head[facing=down,type=sticky]"))
        pistons.add(((4, 7, 0), "minecraft:piston"))  # inert spare piston
        self.assertEqual(measure_layout(pistons, active)["dimensions"], (9, 5, 1))
        self.assertEqual(measure_layout(pistons, active)["volume"], 45)

    def test_only_moving_sticky_requires_clearance(self):
        base = {(0, 0, 0), (4, 4, 0)}
        self.assertEqual(Box.around(base | clearance(set())).dimensions(), (5, 5, 1))
        clear = clearance({(2, 1, 0), (2, 2, 0)})
        self.assertEqual(Box.around(base | clear).dimensions(), (5, 5, 3))
        self.assertEqual(Box.around(base | clearance({(4, 2, 0)})).hi, (5, 4, 1))

    def test_hitbox_touches_and_partial_tunnel_overlap(self):
        lo, hi = hitbox_corners({"bounds": [-0.25, 2.0, 0.75, 1.0, 3.0, 1.01]})
        self.assertEqual((lo, hi), ((-1, 2, 0), (0, 2, 1)))
        for front in ("north", "south", "east", "west"):
            door = Doorway((-3, 1, -5), front)
            for u, v, a, b in ((1, 1, 2, 2), (-1, 1, 1, 2), (1, 2, 3, 4),
                                (-2, -1, 4, 5), (-4, -4, -1, -1)):
                box = Box.around((door.cell(u, v, -3), door.cell(a, b, 4)))
                outside = [door.cell(x, y, z) for x in range(u, a + 1)
                           for y in range(v, b + 1) for z in range(-3, 5)
                           if not (0 <= x < 3 and 0 <= y < 3)]
                corners = outside_passage_corners(door, (box.lo, box.hi))
                if outside:
                    self.assertEqual(Box.around(corners), Box.around(outside))
                else:
                    self.assertFalse(corners)

    def test_frame_fill_is_real_and_never_overwrites(self):
        p = self.door.cell(-1, 0)
        self.data["frame_fill"] = [p]
        scenario = Experiment(Build(self.data), Protocol(1, 10, 4)).scenario("frame")
        self.assertIn(Box(p, p).fill(QUARTZ), scenario["fill"])
        self.assertTrue(all(a["type"] == "use" for a in scenario["actions"]))
        self.data["frame_fill"] = [self.build.input]
        with self.assertRaises(ValueError):
            Build(self.data)

    def test_shell_and_external_control(self):
        box = Box((8, 7, 3), (14, 14, 3))
        ex = Experiment(self.build, Protocol(3, 30, 5), box, remote="repeater")
        self.assertIn(box.fill(AIR), ex.scenario("contained")["fill"])
        self.assertTrue(all(p == self.build.input or not box.contains(p) for p in ex.fixture))
        self.assertEqual(len(ex.scenario("contained")["actions"]), 6)
        self.assertIsNone(placement_error(self.build, box))
        self.assertIsNotNone(placement_error(self.build, Box((9, 7, 3), box.hi)))
        self.assertEqual(Experiment(self.build, ex.protocol, box, idle=True).scenario("idle")["actions"], [])
        boxes = candidates(self.build, {"candidate_box": box.report()}, True)
        self.assertEqual(len(set(boxes)), 64)
        self.assertEqual(sorted(b.report()["volume"] for b in boxes), [b.report()["volume"] for b in boxes])

    def test_declared_air_cannot_excavate_outside_claim(self):
        p = (9, 8, 4)
        self.data["blocks"].append({"pos": p, "state": AIR})
        b = Build(self.data)
        box = Box((8, 7, 3), (14, 14, 3))
        self.assertNotIn(p, Experiment(b, self.ex.protocol, box).cells)

    def test_alternative_input_does_not_veto_direct_input(self):
        box = Box((8, 7, 3), (14, 14, 3)).report()
        direct = dict(passed=True, candidate_box=box, open_layout=box,
                      open_wiring=box, swept_wiring=box, phases=[])

        class Observations:
            replay = False

            def run(self, experiments):
                return {name: direct if ex.kind == "direct" else {"passed": False, "failure": {"rule": "stable_window"}}
                        for name, ex in experiments.items()}

        result = verify(self.build, self.ex.protocol, Observations(), False)
        self.assertEqual(result["status"], "passed")
        self.assertEqual(result["alternative_input"]["status"], "input_bug")
        self.assertEqual(result["contained_box"], box)

    def test_endpoints_without_piston_transport_fail(self):
        frames, old = [], {}
        for state, start, end in self.ex.phases:
            now = dict.fromkeys(self.ex.walls, QUARTZ)
            now.update({p: s for p, s, _ in requirements(self.ex, state) if s != AIR})
            now[self.build.input] = self.build.cells[self.build.input]
            for t in range(start, end + 1):
                delta = {",".join(map(str, p)): now.get(p, AIR) for p in old.keys() | now.keys()
                         if old.get(p, AIR) != now.get(p, AIR)}
                frames.append(dict(tick=t, gameTime=t, blocks=delta, entities=[], pistonMotions=[], inputSupported=True))
                old = now
        result = evaluate(self.ex, {"version": "26.3", "frames": frames})
        self.assertEqual(result["failure"]["rule"], "piston_transport")
        self.assertEqual(len(result["failure"]["missing_cells"]), 9)

    def test_survival_special_states_and_operator_blocks(self):
        self.data["entities"] = [{"type": "minecraft:wither_skull", "pos": [6.5, 7, 3], "data": {"NoAI": True}}]
        for idx, state in enumerate(("stone_pressure_plate[powered=false]", "tripwire_hook[attached=true]",
                                     "observer[powered=true]")):
            self.data["blocks"].append({"pos": [6, 5 + idx, 3], "state": "minecraft:" + state})
        b = Build(self.data)
        self.assertIn("NoAI:1b", b.entities[0]["nbt"])
        self.data["blocks"][-1]["state"] = "minecraft:command_block"
        with self.assertRaisesRegex(ValueError, "operator"):
            Build(self.data)

    def test_full_native_fields_and_matching_entity_id(self):
        cart = {"type": "minecraft:minecart", "pos": [8.5, 7.1, 3.5], "data": {
            "id": "minecraft:minecart", "Air": 300, "OnGround": True, "NoGravity": False,
            "Passengers": [{"id": "minecraft:villager", "Brain": {"memories": {}}, "Air": -1}]}}
        self.data["entities"] = [cart]
        native = Build(self.data).entities[0]["nbt"]
        for value in ("Air:300", "Air:-1", "OnGround:1b", "memories:{}"):
            self.assertIn(value, native)
        cart["data"]["Air"] = 32768
        with self.assertRaisesRegex(ValueError, "Air"):
            Build(self.data)
        cart["data"].update(Air=300, id="minecraft:cow")
        with self.assertRaisesRegex(ValueError, "conflicting entity type"):
            Build(self.data)
        cart["type"] = "minecraft:command_block_minecart"
        with self.assertRaisesRegex(ValueError, "operator"):
            Build(self.data)

    def test_stored_items_can_circulate_and_sensors_can_be_isolated(self):
        item = {"c": {"Slot": {"b": 0}, "id": "minecraft:stone", "count": 10}}
        stock = item_counts([item])
        cart = {"type": "minecraft:chest_minecart", "nbt": {"c": {"Items": [item]}}}
        self.assertEqual(stock, item_counts(held_items(cart["nbt"])))
        loose = {"type": "minecraft:item", "nbt": {"c": {"Item": item}}}
        self.assertEqual(stock, item_counts(held_items(loose["nbt"])))
        p = (7, 5, 0)
        cavity = Box((6, 4, -1), (8, 6, 1))
        world = {q: "minecraft:white_wool" for q in clearance({p})}
        self.assertFalse(outside_vibrations(self.door, cavity, world, p, 8))
        world.pop((7, 6, 0))
        self.assertTrue(outside_vibrations(self.door, cavity, world, p, 8))

    def test_storage_keeps_operator_and_survival_item_restrictions(self):
        stack = {"slot": 0, "item": "minecraft:stone", "count": 1}
        self.data["blocks"].append({"pos": [6, 7, 3], "state": "minecraft:barrel", "inventory": [stack]})
        Build(self.data)
        for item in ("budding_amethyst", "spawner"):
            stack["item"] = "minecraft:" + item
            with self.assertRaisesRegex(ValueError, item):
                Build(self.data)
        stack["item"] = "minecraft:command_block_minecart"
        with self.assertRaisesRegex(ValueError, "operator item"):
            Build(self.data)

    def test_an_undersized_claim_expands_for_entities_only(self):
        claim = self.build.claim = Box((8, 7, 3), (14, 14, 3))
        entity = Box((8, 7, 2), (9, 8, 4))
        wiring = Box((6, 7, 3), claim.hi)
        full = Box.around((claim.lo, claim.hi, entity.lo, entity.hi))
        reference = {"candidate_box": wiring.report(), "entity_box": entity.report()}
        self.assertEqual(candidates(self.build, reference, True), [full])
        raw = Box((8, 7, 2), (9, 8, 5))
        reference["raw_entity_box"] = raw.report()
        self.assertEqual(candidates(self.build, reference, False), [full, Box(full.lo, (14, 14, 5))])
        self.assertEqual(candidates(self.build, {"candidate_box": wiring.report()}, True), [claim])

    def test_only_enclosed_idle_motion_enlarges_the_scored_box(self):
        tight = Box((8, 7, 3), (14, 14, 3))
        full = Box((8, 7, 2), (14, 14, 3))
        class Observations:
            replay = False

            def run(self, experiments):
                result = {}
                for name, ex in experiments.items():
                    if ex.cavity == tight and ex.idle:
                        result[name] = {"passed": False, "failure": {"rule": "entity_hitbox_outside",
                                                                     "required_box": full.report()}}
                    else:
                        result[name] = dict(passed=True, phases=[], candidate_box=tight.report(),
                                            open_layout={}, open_wiring={}, swept_wiring={})
                return result

        for claim in (None, tight):
            self.build.claim = claim
            report = verify(self.build, self.ex.protocol, Observations(), False)
            self.assertEqual([t["box"] for t in report["trials"]], [tight.report(), full.report()])
            self.assertEqual(report["contained_box"]["volume"], 112)
            self.assertTrue(report["trials"][-1]["opposite_idle"]["passed"])

    def test_ai_dependence_is_retested_with_normal_gameplay(self):
        box = Box((8, 7, 3), (14, 14, 3)).report()
        self.build.claim = Box.parse(box)

        class Observations:
            replay = False
            fail_on_delay = False

            def run(self, experiments):
                return {name: dict(passed=not (ex.disable_mob_ai or (self.fail_on_delay and "-delay-" in name)),
                                   phases=[], candidate_box=box, open_layout={}, open_wiring={}, swept_wiring={},
                                   active_mob_ai=[] if ex.disable_mob_ai else ["minecraft:cow"])
                        for name, ex in experiments.items()}

        runner = Observations()
        result = verify(self.build, self.ex.protocol, runner, False)
        self.assertEqual(result["status"], "passed")
        self.assertEqual(len(result["trials"][0]["normal_timing"]), 2)
        self.assertNotIn("review", json.dumps(result))
        runner.fail_on_delay = True
        result = verify(self.build, self.ex.protocol, runner, False)
        self.assertEqual(result["status"], "failed")
        self.assertEqual(result["trials"][0]["failure"]["rule"], "input_timing_dependence")

    def test_invalid_positions_or_unrepresented_data(self):
        for bad in (True, "8", 10.1):
            self.data["blocks"][0]["pos"][0] = bad
            with self.assertRaises(ValueError):
                Build(self.data)
        self.data["blocks"][0]["pos"][0] = 9
        self.data["blocks"][0]["nbt"] = "{opaque_raw_text"
        with self.assertRaises(ValueError):
            Build(self.data)

    def test_container_entity_passengers_and_native_item(self):
        self.data["entities"] = [{"type": "minecraft:hopper_minecart", "pos": [8, 7, 3],
                                  "inventory": [{"slot": 4, "item": "minecraft:stone", "count": 2}]},
                                 {"type": "minecraft:minecart", "pos": [6, 7, 3], "data": {
                                     "Passengers": [{"id": "minecraft:cow"}]}},
                                 {"type": "minecraft:item", "pos": [5, 7, 3], "data": {
                                     "Item": {"id": "minecraft:quartz", "count": 1}}}]
        b = Build(self.data)
        self.assertIn("Items", b.entities[0]["nbt"])
        self.assertIn("Passengers", b.entities[1]["nbt"])
        self.data["entities"][1]["data"]["Passengers"][0]["id"] = "minecraft:command_block_minecart"
        with self.assertRaisesRegex(ValueError, "operator"):
            Build(self.data)

    def test_reuse_checks_transfers_wear_and_multi_cycle_reset(self):
        item = "minecraft:shears"
        def observations(amounts, damage=0):
            tr = Reuse()
            for i, count in enumerate(amounts):
                stack = {"c": {"id": item, "count": count, "components": {"c": {"minecraft:damage": damage * i}}}}
                tr.update({"A": {"nbt": {"c": {"Items": [stack]}}} if count else None})
                tr.sample("closed", [], {})
            return tr.assessment(False)
        self.assertFalse(repeated_loss([6, 5, 4, 6, 5, 4]))
        self.assertTrue(repeated_loss([6, 5, 4, 4]))
        self.assertTrue(any("wear" in w for w in observations([1, 1, 1, 1], 1)[0]))
        self.assertTrue(observations([8, 7, 6, 6])[0])
        self.assertFalse(observations([3, 2, 1, 0, 0, 0])[0])
        self.data.update(cycle_period=3, transition_ticks=520)
        self.assertEqual(Protocol(3, 400, 40).for_build(Build(self.data)), Protocol(6, 520, 40))
        self.data["cycle_period"] = 10000000
        with self.assertRaises(RecorderLimit):
            Protocol(3, 400, 40).for_build(Build(self.data))


if __name__ == "__main__":
    unittest.main()
