import RedstoneProps.ComparatorOutputIsClosedForm
import RedstoneProps.ComparatorDelayIsTwoTicks.Common
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The analog (hexadecimal) adder: `min (a + b) 15` with three comparators

The adder of two signal strengths that redstone builders call the analog or hex adder. Signal
strength cannot be added directly, but it can be subtracted, and `a + b` is `15 - ((15 - a) - b)`
as long as it does not pass 15:

* `C1`, a comparator in subtract mode with a block of redstone behind it, turns the side input
  `a` into `15 - a` (the analog inverter);
* `C2`, in subtract mode directly behind `C1`, takes `b` off: `(15 - a) - b`, never below zero;
* `C3`, in subtract mode with a block of redstone behind it, has `C2` pointing at its side and
  inverts once more: `15 - ((15 - a) - b) = min (a + b) 15`.

So the sum saturates at 15: when `a + b ≥ 15` the middle comparator is off and the output is 15.

```
z = -2:      A                      A, B: the sources of a and b (weighted pressure plates)
z = -1:      Sa      R3             Sa, Sb: comparators that read them (compare mode), pointing
z =  0:  R1  C1  C2  C3                     at the sides of C1 and C2
z =  1:          Sb                 R1, R3: blocks of redstone
z =  2:          B                  C1, C2: read west, emit east; C3: reads north, emits south
x =     -1   0   1   2              y = 1, on a stone floor
```

`C2` reads `C1` directly: a comparator behind a comparator gets exactly the strength the first
one emits, and a comparator that points at a side is a side input of exactly its output, so no
strength is lost to dust. The layout is this file's own arrangement of the usual design.

**The inputs.** Each input is a light weighted pressure plate whose state is the strength `v`,
placed by the schedule (`.set`) in the cell that `Sa` or `Sb` reads. Nothing stands on the
plates, and nothing makes them count what stands on them: a plate counts only when an entity
touches it while it is off, or in a scheduled tick, and only a count schedules one
(`formal/Redstone/Redstone/Component/PressurePlate.lean`). So a plate placed with the power `v`
keeps it, and gives `v` to the comparator behind it, for every `v` from 0 to 15. (Blocks whose state
alone gives a comparator its strength through `hasAnalogOutputSignal` do not reach every strength:
composters give 0..8, cakes 2..14 in steps of two, respawn anchors 0, 3, 7, 11, 15; none gives
9 or 13.)

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with both inputs 0, is at rest and gives 0.
* `adds`: **the table for all 256 pairs `a, b ∈ 0..15`.** One run changes one input at a
  time, walking through the 16 × 16 grid row by row (`pairs`, a boustrophedon); after each
  change and six game ticks (eight when `a` changes) the side comparators read `a` and `b`, the
  output comparator `C3` emits `min (a + b) 15`, all five comparators are in their places, and
  the level is at rest. Every sum from 0 to 30 is reached; the 136 pairs with `a + b ≥ 15` show
  the saturation.
* `pairs_complete`: every pair `a, b ≤ 15` is in the walk.
* `saturated_for_ever`: the level the walk ends in, `15 + 0`, stays at rest with the output 15.
* `formula`: what the three comparators compute is `min (a + b) 15` for all strengths
  `a, b ≤ 15`, from the closed form of the comparator (`Comparator.output`,
  `formal/RedstoneProps/RedstoneProps/ComparatorOutputIsClosedForm.lean`), apart from the level.

Checked on its own, the file takes 116 s of processor time,
90 s of it in the kernel (1562 game ticks), and 2.0 GB.

## Not proved here

* **Both inputs changing in the same game tick**, and what the output shows while a change is
  on its way (the run looks only at the settled levels).
* **Other sources of the inputs.** `Sa` and `Sb` see only the strength of the cell they read,
  but the table is proved for the plates above, not for every block that gives the same
  strength.
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Redstone.Theorems.Arithmetic.AnalogAdder

open Redstone.Theorems.Analog (floor emitted)
open Redstone.Theorems.Pulse (after)
open Redstone.Component

/-- The inverter of `a`: subtract mode, a block of redstone behind it. -/
def c1 : Pos := ⟨0, 1, 0⟩

/-- `(15 - a) - b`: subtract mode, reads `c1` directly. -/
def c2 : Pos := ⟨1, 1, 0⟩

/-- The output, `15 - c2`: subtract mode, a block of redstone behind it, `c2` at its side. -/
def c3 : Pos := ⟨2, 1, 0⟩

/-- The comparator that reads the source of `a` and points at the side of `c1`. -/
def sa : Pos := ⟨0, 1, -1⟩

/-- The comparator that reads the source of `b` and points at the side of `c2`. -/
def sb : Pos := ⟨1, 1, 1⟩

/-- The source of `a`. -/
def pa : Pos := ⟨0, 1, -2⟩

/-- The source of `b`. -/
def pb : Pos := ⟨1, 1, 2⟩

/-- The source of the strength `v`, from 0 to 15: a light weighted pressure plate with the power
`v` and nothing on it. -/
def source (v : ℕ) : Block :=
  .weightedPressurePlate .light_weighted_pressure_plate ⟨Fin.ofNat 16 v⟩

/-- The adder with both inputs 0: `c1` and `c2` emit 15, `c3` nothing. -/
def circuit : Level :=
  .ofCells (floor [-1, 0, 1, 2] [-2, -1, 0, 1, 2] ++
    [(⟨-1, 1, 0⟩, .plain .redstone_block), (⟨2, 1, -1⟩, .plain .redstone_block),
      (c1, .comparator ⟨.west, .subtract, true⟩), (c2, .comparator ⟨.west, .subtract, true⟩),
      (c3, .comparator ⟨.north, .subtract, false⟩), (sa, .comparator ⟨.north, .compare, false⟩),
      (sb, .comparator ⟨.south, .compare, false⟩), (pa, source 0), (pb, source 0)])
    [(c1, .comparator { output := 15 }), (c2, .comparator { output := 15 })]

/-- The 256 pairs `(a, b)`, `a` and `b` from 0 to 15, in the order of the run: `b` goes up for
even `a` and down for odd `a`, so that one input changes at a time. -/
def pairs : List (ℕ × ℕ) :=
  (List.range 16).flatMap fun a =>
    ((if a % 2 = 0 then List.range 16 else (List.range 16).reverse).map fun b => (a, b))

/-- Every pair of strengths up to 15 is in the walk. -/
theorem pairs_complete : ∀ a b : Fin 16, ((a : ℕ), (b : ℕ)) ∈ pairs := by
  intro a b
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨a, a.2, b, ?_, rfl⟩
  split <;> simp [b.2]

assert_standard_axioms pairs_complete

/-- The change from one pair of the walk to the next: the source of the input that changes is
set, and eight game ticks follow if it is `a`, six if it is `b` (eight for the first change,
the first time the output comparator `C3` reacts). -/
def change : (ℕ × ℕ) → (ℕ × ℕ) → Schedule
  | (a, b), (a', b') =>
    if a = a' then .first [.set pb (source b')] (if (a, b) = (0, 0) then 8 else 6)
    else .first [.set pa (source a')] 8

/-- The whole walk, 1562 game ticks. -/
def schedule : Schedule :=
  ((pairs.zip pairs.tail).map fun (p, q) => change p q).flatten

checkpoints state := schedule from circuit

/-- What is read off a level: what `Sa` and `Sb` emit (the inputs `a` and `b`) and what `C3`
emits (the sum). -/
def reading (l : Level) : Option (ℕ × ℕ × ℕ) := do
  return (← emitted l sa, ← emitted l sb, ← emitted l c3)

/-- The five comparators are in their places. -/
def inPlace (l : Level) : Bool :=
  [c1, c2, c3, sa, sb].all fun p => match l.blockAt p with
    | .comparator _ => true
    | _ => false

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- The game ticks after which the pairs of the walk, from the second on, are read. -/
def times : List ℕ :=
  [8, 14, 20, 26, 32, 38, 44, 50, 56, 62, 68, 74, 80, 86, 92, 100, 106, 112, 118, 124, 130, 136,
    142, 148, 154, 160, 166, 172, 178, 184, 190, 198, 204, 210, 216, 222, 228, 234, 240, 246, 252,
    258, 264, 270, 276, 282, 288, 296, 302, 308, 314, 320, 326, 332, 338, 344, 350, 356, 362, 368,
    374, 380, 386, 394, 400, 406, 412, 418, 424, 430, 436, 442, 448, 454, 460, 466, 472, 478, 484,
    492, 498, 504, 510, 516, 522, 528, 534, 540, 546, 552, 558, 564, 570, 576, 582, 590, 596, 602,
    608, 614, 620, 626, 632, 638, 644, 650, 656, 662, 668, 674, 680, 688, 694, 700, 706, 712, 718,
    724, 730, 736, 742, 748, 754, 760, 766, 772, 778, 786, 792, 798, 804, 810, 816, 822, 828, 834,
    840, 846, 852, 858, 864, 870, 876, 884, 890, 896, 902, 908, 914, 920, 926, 932, 938, 944, 950,
    956, 962, 968, 974, 982, 988, 994, 1000, 1006, 1012, 1018, 1024, 1030, 1036, 1042, 1048, 1054,
    1060, 1066, 1072, 1080, 1086, 1092, 1098, 1104, 1110, 1116, 1122, 1128, 1134, 1140, 1146, 1152,
    1158, 1164, 1170, 1178, 1184, 1190, 1196, 1202, 1208, 1214, 1220, 1226, 1232, 1238, 1244, 1250,
    1256, 1262, 1268, 1276, 1282, 1288, 1294, 1300, 1306, 1312, 1318, 1324, 1330, 1336, 1342, 1348,
    1354, 1360, 1366, 1374, 1380, 1386, 1392, 1398, 1404, 1410, 1416, 1422, 1428, 1434, 1440, 1446,
    1452, 1458, 1464, 1472, 1478, 1484, 1490, 1496, 1502, 1508, 1514, 1520, 1526, 1532, 1538, 1544,
    1550, 1556, 1562]

/-- The sum the adder should show. -/
def expected (p : ℕ × ℕ) : Option (ℕ × ℕ × ℕ) := some (p.1, p.2, min (p.1 + p.2) 15)

/-- The level as built is at rest and shows `0 + 0 = 0`. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ reading circuit = some (0, 0, 0) ∧ inPlace circuit = true := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The table of the adder for all 256 pairs `a, b ∈ 0..15`.** After each change of the walk
the comparators read `a` and `b` and the output is `min (a + b) 15`; all five comparators are
in their places, the level is at rest, and the model has reached no bound. -/
theorem adds :
    after reading schedule circuit times = pairs.tail.map expected ∧
      after inPlace schedule circuit times = List.replicate 255 true ∧
      after atRest schedule circuit times = List.replicate 255 true ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, times, List.map_cons, List.map_nil]
  rw [state_run_8, state_run_14, state_run_20, state_run_26, state_run_32, state_run_38,
    state_run_44, state_run_50, state_run_56, state_run_62, state_run_68, state_run_74,
    state_run_80, state_run_86, state_run_92, state_run_100, state_run_106, state_run_112,
    state_run_118, state_run_124, state_run_130, state_run_136, state_run_142, state_run_148,
    state_run_154, state_run_160, state_run_166, state_run_172, state_run_178, state_run_184,
    state_run_190, state_run_198, state_run_204, state_run_210, state_run_216, state_run_222,
    state_run_228, state_run_234, state_run_240, state_run_246, state_run_252, state_run_258,
    state_run_264, state_run_270, state_run_276, state_run_282, state_run_288, state_run_296,
    state_run_302, state_run_308, state_run_314, state_run_320, state_run_326, state_run_332,
    state_run_338, state_run_344, state_run_350, state_run_356, state_run_362, state_run_368,
    state_run_374, state_run_380, state_run_386, state_run_394, state_run_400, state_run_406,
    state_run_412, state_run_418, state_run_424, state_run_430, state_run_436, state_run_442,
    state_run_448, state_run_454, state_run_460, state_run_466, state_run_472, state_run_478,
    state_run_484, state_run_492, state_run_498, state_run_504, state_run_510, state_run_516,
    state_run_522, state_run_528, state_run_534, state_run_540, state_run_546, state_run_552,
    state_run_558, state_run_564, state_run_570, state_run_576, state_run_582, state_run_590,
    state_run_596, state_run_602, state_run_608, state_run_614, state_run_620, state_run_626,
    state_run_632, state_run_638, state_run_644, state_run_650, state_run_656, state_run_662,
    state_run_668, state_run_674, state_run_680, state_run_688, state_run_694, state_run_700,
    state_run_706, state_run_712, state_run_718, state_run_724, state_run_730, state_run_736,
    state_run_742, state_run_748, state_run_754, state_run_760, state_run_766, state_run_772,
    state_run_778, state_run_786, state_run_792, state_run_798, state_run_804, state_run_810,
    state_run_816, state_run_822, state_run_828, state_run_834, state_run_840, state_run_846,
    state_run_852, state_run_858, state_run_864, state_run_870, state_run_876, state_run_884,
    state_run_890, state_run_896, state_run_902, state_run_908, state_run_914, state_run_920,
    state_run_926, state_run_932, state_run_938, state_run_944, state_run_950, state_run_956,
    state_run_962, state_run_968, state_run_974, state_run_982, state_run_988, state_run_994,
    state_run_1000, state_run_1006, state_run_1012, state_run_1018, state_run_1024, state_run_1030,
    state_run_1036, state_run_1042, state_run_1048, state_run_1054, state_run_1060, state_run_1066,
    state_run_1072, state_run_1080, state_run_1086, state_run_1092, state_run_1098, state_run_1104,
    state_run_1110, state_run_1116, state_run_1122, state_run_1128, state_run_1134, state_run_1140,
    state_run_1146, state_run_1152, state_run_1158, state_run_1164, state_run_1170, state_run_1178,
    state_run_1184, state_run_1190, state_run_1196, state_run_1202, state_run_1208, state_run_1214,
    state_run_1220, state_run_1226, state_run_1232, state_run_1238, state_run_1244, state_run_1250,
    state_run_1256, state_run_1262, state_run_1268, state_run_1276, state_run_1282, state_run_1288,
    state_run_1294, state_run_1300, state_run_1306, state_run_1312, state_run_1318, state_run_1324,
    state_run_1330, state_run_1336, state_run_1342, state_run_1348, state_run_1354, state_run_1360,
    state_run_1366, state_run_1374, state_run_1380, state_run_1386, state_run_1392, state_run_1398,
    state_run_1404, state_run_1410, state_run_1416, state_run_1422, state_run_1428, state_run_1434,
    state_run_1440, state_run_1446, state_run_1452, state_run_1458, state_run_1464, state_run_1472,
    state_run_1478, state_run_1484, state_run_1490, state_run_1496, state_run_1502, state_run_1508,
    state_run_1514, state_run_1520, state_run_1526, state_run_1532, state_run_1538, state_run_1544,
    state_run_1550, state_run_1556, state_run_1562, state_run]
  circuit_decide

assert_standard_axioms adds

/-- **For ever.** The level after the walk, `15 + 0`, stays at rest with the output 15. -/
theorem saturated_for_ever (n : ℕ) :
    reading (rules.steps n (rules.runSchedule schedule circuit)) = some (15, 0, 15) ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [reading, Redstone.Theorems.Analog.emitted_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms saturated_for_ever

/-- **The formula for all strengths.** Three comparators in subtract mode, the first and the
last with 15 at the back, compute `min (a + b) 15` from the side inputs `a` and `b`, for all
`a, b ≤ 15`. -/
theorem formula (a b : ℕ) (ha : a ≤ 15) (hb : b ≤ 15) :
    Comparator.output .subtract 15 (Comparator.output .subtract
      (Comparator.output .subtract 15 a) b) = min (a + b) 15 := by
  simp only [Comparator.output_subtract]
  omega

assert_standard_axioms formula

end Redstone.Theorems.Arithmetic.AnalogAdder
