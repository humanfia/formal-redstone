-- Heavy chain:
import Redstone.Props.Theorems.Memory.TorchJKFlipFlop

/-!
# The torch-only JK flip-flop: set and toggle

The last four rows of the table of `Redstone/Props/Theorems/Memory/TorchJKFlipFlop.lean`: the run
goes on from the level that file ends in (both levers off, `Q = 0`, at rest), with four more
clock pulses: set from 0, set from 1, toggle from 1, toggle from 0. Then `J` and `K` are
switched off, and the blocks are those the circuit started with. A file of its own because
dust is what the kernel evaluates slowly (see `TorchJKFlipFlop.lean`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.TorchJKFlipFlop

/-- The last four pulses, with `(J, K)` = (1,0), (1,0), (1,1), (1,1) and `Q` before them 0, 1,
1, 0; then `J` and `K` off, 12 game ticks. The rising edges come 13, 65, 117 and 169 game ticks
after the start of this part. -/
def scheduleTwo : Schedule :=
  pulse [leverJ] ++ pulse [] ++ pulse [leverK] ++ pulse [] ++
    .first [.use leverJ .up, .use leverK .up] 12

checkpoints second := scheduleTwo from state_208

/-- **Set and toggle.** As `table`, for the last four pulses, after the first four. -/
theorem table_set_toggle :
    ([12, 32, 52, 64, 84, 104, 116, 136, 156, 168, 188, 208].map fun k =>
        state (rules.runSchedule (scheduleTwo.take k) (rules.runSchedule schedule circuit))) =
      [(some true, some false, some false, some 0), (some true, some false, some true, some 15),
        (some true, some false, some false, some 15), (some true, some false, some false, some 15),
        (some true, some false, some true, some 15), (some true, some false, some false, some 15),
        (some true, some true, some false, some 15), (some true, some true, some true, some 0),
        (some true, some true, some false, some 0), (some true, some true, some false, some 0),
        (some true, some true, some true, some 15), (some true, some true, some false, some 15)] ∧
      (rules.runSchedule (scheduleTwo.take 208) (rules.runSchedule schedule circuit)).overflow =
        false := by
  simp only [List.map_cons, List.map_nil]
  rw [state_run, second_run_12, second_run_32, second_run_52, second_run_64, second_run_84,
    second_run_104, second_run_116, second_run_136, second_run_156, second_run_168, second_run_188,
    second_run_208]
  circuit_decide

assert_standard_axioms table_set_toggle

/-- **The levels of the last four rows are at rest**, as in `rests`. -/
theorem rests_set_toggle :
    (rules.runSchedule (scheduleTwo.take 12) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 32) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 52) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 64) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 84) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 104) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 116) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 136) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 156) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 168) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 188) (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule (scheduleTwo.take 208)
        (rules.runSchedule schedule circuit)).Quiescent := by
  rw [state_run, second_run_12, second_run_32, second_run_52, second_run_64, second_run_84,
    second_run_104, second_run_116, second_run_136, second_run_156, second_run_168,
    second_run_188, second_run_208]
  circuit_decide

assert_standard_axioms rests_set_toggle

/-- **Timing of a set.** The clock lever is used 13 game ticks into this part with `J = 1`: `Q`
is 0 after 19 game ticks and 15 after 20. -/
theorem set_timing :
    q (rules.runSchedule (scheduleTwo.take 19) (rules.runSchedule schedule circuit)) = some 0 ∧
      q (rules.runSchedule (scheduleTwo.take 20) (rules.runSchedule schedule circuit)) =
        some 15 := by
  rw [state_run, second_run_19, second_run_20]
  circuit_decide

assert_standard_axioms set_timing

/-- After the eight pulses and the levers off, the blocks and block entities are those the
circuit started with, and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule scheduleTwo (rules.runSchedule schedule circuit)).world = circuit.world ∧
      (rules.runSchedule scheduleTwo (rules.runSchedule schedule circuit)).blockEntities =
        circuit.blockEntities ∧
      (rules.runSchedule scheduleTwo (rules.runSchedule schedule circuit)).Quiescent ∧
      (rules.runSchedule scheduleTwo (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, second_run]
  circuit_decide

assert_standard_axioms back_to_start

end Redstone.Theorems.Memory.TorchJKFlipFlop
