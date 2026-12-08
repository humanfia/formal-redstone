import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# Dust up a step, cut by a block

Dust climbs a step: a piece on the floor and a piece on top of the block next to it are
connected, and the upper one has one unit of power less. A solid block on top of the *lower*
piece cuts the connection, although the two pieces of dust are untouched: this is the usual
way to keep two diagonal wires apart, and the way a piston switches a wire by moving a block.
Seen from the south (`z = 0`; `x` to the right, `y` upwards):

```
y = 2:      C  u  E  M     u: upper dust, on the block B      L: lever
y = 1:   L  d  B           d: lower dust, on the floor
y = 0:   S  S  S           C: the cell above d: empty (`open`), or a stone block (`covered`)
    x =  0  1  2  3  4     E: stone block the upper dust points into      M: lamp behind E
```

The lamp shows whether the upper dust has power: the dust powers the block `E` it points
into, and `E` lights the lamp.

Two levels are loaded raw, both at rest (`circuit_quiescent`): `open` with the cell `C` empty,
where the lower dust connects up the block, and `covered` with a stone block at `C`, where the
lower dust does not connect upwards and the upper dust, connected to nothing, is a cross.

What is proved:

* **open**: the lever is switched on before game tick 1, and in that game tick the lower dust
  has power 15, the upper dust 14, and the lamp is lit (`climbs`);
* **covered**: the lever is switched on before game tick 1; the lower dust has power 15, and
  **the upper dust stays at 0** and the lamp dark (`cut`), for ever (`cut_for_ever`);
* the block is destroyed before game tick 3: in that game tick the lower dust connects up the
  block again, the upper dust has power 14 and the lamp is lit (`restored`);
* the lever is switched off before game tick 6; when the lamp has gone dark the blocks are
  exactly those of `open`, at rest (`ends_open`). So the raw `covered` level is the `open` one
  with the block added, as the game itself shapes the dust;
* **setting the block**, the other way round: from `open`, `Level.setBlock` of a stone block at
  `C` gives the `covered` level itself, two game ticks older (`set_cuts`); with the lever on,
  the upper dust loses its power in the game tick in which the block is set, the lamp goes
  dark three game ticks later, and the blocks are then those of `covered` with the lever on,
  at rest (`set_cuts_powered`);
* the same step with the lamp directly behind the upper dust, in place of `E` (`coveredNear`):
  destroying the block lights the lamp in the same game tick (`restored_near`).

The generic statement is `Dust.wireReach_of_covered`
(`formal/RedstoneProps/RedstoneProps/DustPowersOnlyWhereConnected.lean`).

## What made the last two expensive

Setting the block, and destroying it with the lamp next to the dust, could not be checked
until the model wrote its block states out before storing them: the kernel stopped with a
deterministic timeout after about 70 s and 5 GB, or needed more than 50 GB. In both, a piece of
dust whose state was recomputed by `Dust.connectionState` earlier in the game tick receives
another shape update that recomputes it (the block is set, the upper dust becomes a cross, the
lower dust is recomputed, and its shape update comes back to the upper dust; or the lamp
lights and sends a shape update to the upper dust that has just become a line). The first
result was stored in the level as the expression that computes it, and the second one was
compared with it: two expressions, each with the level it was computed from. Comparing them
is what the kernel could not do; evaluating either is a matter of milliseconds. The model now
writes a state out before it compares or stores it (`Block.strict` in
`formal/Redstone/Redstone/Mechanics/Update.lean`), and
the game tick in which the block is set takes 0.4 s.
-/

set_option Elab.async false

namespace Redstone.Theorems.Wire.DiagonalCut

/-- The position of the lever. -/
def lever : Pos := ⟨0, 1, 0⟩

/-- The lower dust, on the floor. -/
def lower : Pos := ⟨1, 1, 0⟩

/-- The upper dust, on the block. -/
def upper : Pos := ⟨2, 2, 0⟩

/-- The cell above the lower dust, where the cutting block is. -/
def cover : Pos := ⟨1, 2, 0⟩

/-- The lamp, behind the stone block the upper dust points into. -/
def lamp : Pos := ⟨4, 2, 0⟩

/-- The lower dust: connected to the lever in the west and, to the east, either up the block
(`.up`) or just to its side (`.side`). -/
def lowerState (east : RedstoneSide) (power : Fin 16) : Block :=
  .redstoneWire ⟨east, .none, power, .none, .side⟩

/-- The upper dust while it is connected to the lower one: a line from west to east. -/
def upperState (power : Fin 16) : Block := .redstoneWire ⟨.side, .none, power, .none, .side⟩

/-- The upper dust while it is cut off: connected to nothing, so a cross, without power. -/
def upperCut : Block := .redstoneWire ⟨.side, .side, 0, .side, .side⟩

/-- What both levels share: the floor, the block of the step, the lever, the block behind the
upper dust and the lamp. -/
def frame : List (Pos × Block) :=
  [(⟨0, 0, 0⟩, .plain .stone), (⟨1, 0, 0⟩, .plain .stone), (⟨2, 0, 0⟩, .plain .stone),
    (⟨2, 1, 0⟩, .plain .stone), (lever, .lever ⟨.floor, .north, false⟩),
    (⟨3, 2, 0⟩, .plain .stone), (lamp, .redstoneLamp ⟨false⟩)]

/-- The step with nothing above the lower dust: the two pieces of dust are connected. -/
def «open» : Level := .ofCells (frame ++ [(lower, lowerState .up 0), (upper, upperState 0)])

/-- The step with a stone block above the lower dust: the two pieces are cut apart. -/
def covered : Level :=
  .ofCells (frame ++ [(lower, lowerState .side 0), (upper, upperCut), (cover, .plain .stone)])

/-- For the open level: the lever on before game tick 1; two game ticks. -/
def openSchedule : Schedule := .first [.use lever .up] 2

/-- For the covered level: the lever on before game tick 1, the block destroyed before game
tick 3, the lever off before game tick 6; eleven game ticks. -/
def schedule : Schedule :=
  .first [.use lever .up] 2 ++ .first [.destroy cover] 3 ++ .first [.use lever .up] 6

/-- For the open level with the lever off: the block is set before game tick 1; two game
ticks. -/
def coverSchedule : Schedule := .first [.set cover (.plain .stone)] 2

/-- For the open level with the lever on: the lever is switched on before game tick 1 and the
block is set before game tick 3; eight game ticks. -/
def coverOnSchedule : Schedule :=
  .first [.use lever .up] 2 ++ .first [.set cover (.plain .stone)] 6

/-- The lamp of the variant in which it is directly behind the upper dust. -/
def nearLamp : Pos := ⟨3, 2, 0⟩

/-- The covered step with the lamp directly behind the upper dust, in place of the stone
block the dust points into. -/
def coveredNear : Level :=
  .ofCells [(⟨0, 0, 0⟩, .plain .stone), (⟨1, 0, 0⟩, .plain .stone), (⟨2, 0, 0⟩, .plain .stone),
    (⟨2, 1, 0⟩, .plain .stone), (lever, .lever ⟨.floor, .north, false⟩),
    (nearLamp, .redstoneLamp ⟨false⟩), (lower, lowerState .side 0), (upper, upperCut),
    (cover, .plain .stone)]

/-- For the variant: the lever on before game tick 1, the block destroyed before game tick 3;
five game ticks. -/
def nearSchedule : Schedule := .first [.use lever .up] 2 ++ .first [.destroy cover] 3

checkpoints free := openSchedule from «open»
checkpoints state := schedule from covered
checkpoints shut := coverSchedule from «open»
checkpoints shutOn := coverOnSchedule from «open»
checkpoints near := nearSchedule from coveredNear

/-- What is observed: the lower dust, the upper dust, the lamp. -/
def observe (l : Level) : List Block := l.blocksAt [lower, upper, lamp]

/-- Both levels as built are at rest, with everything off. -/
theorem circuit_quiescent :
    «open».Quiescent ∧ covered.Quiescent ∧
      observe «open» = [lowerState .up 0, upperState 0, .redstoneLamp ⟨false⟩] ∧
      observe covered = [lowerState .side 0, upperCut, .redstoneLamp ⟨false⟩] := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Dust climbs a step and loses one unit of power.** In the open level, in the game tick in
which the lever is switched on, the lower dust has power 15, the upper dust 14, and the lamp
is lit. -/
theorem climbs :
    observe (rules.runSchedule (openSchedule.take 1) «open») =
        [lowerState .up 15, upperState 14, .redstoneLamp ⟨true⟩] ∧
      (rules.runSchedule (openSchedule.take 1) «open»).overflow = false := by
  rw [free_run_1]
  circuit_decide

assert_standard_axioms climbs

/-- **A block above the lower dust cuts the wire.** In the covered level the lever is switched
on before game tick 1: the lower dust has power 15, the upper dust none, and the lamp stays
dark. -/
theorem cut :
    (rules.runSchedule (schedule.take 1) covered).blockAt cover = .plain .stone ∧
      observe (rules.runSchedule (schedule.take 1) covered) =
        [lowerState .side 15, upperCut, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule (schedule.take 1) covered).overflow = false := by
  rw [state_run_1]
  circuit_decide

assert_standard_axioms cut

/-- While the block is there the level is at rest: with the lever on, the upper dust stays
without power for ever. -/
theorem cut_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule (schedule.take 2) covered)) =
        [lowerState .side 15, upperCut, .redstoneLamp ⟨false⟩] ∧
      (rules.steps n (rules.runSchedule (schedule.take 2) covered)).overflow = false := by
  rw [state_run_2, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms cut_for_ever

/-- **Removing the block restores the wire**, in the game tick in which it is destroyed: the
lower dust connects up the block, the upper dust has power 14 and the lamp is lit. -/
theorem restored :
    (rules.runSchedule (schedule.take 3) covered).blockAt cover = .AIR ∧
      observe (rules.runSchedule (schedule.take 3) covered) =
        [lowerState .up 15, upperState 14, .redstoneLamp ⟨true⟩] ∧
      (rules.runSchedule (schedule.take 3) covered).overflow = false := by
  rw [state_run_3]
  circuit_decide

assert_standard_axioms restored

/-- The lever is switched off before game tick 6: the dust is dark in that game tick, the lamp
after game tick 9, and at the end the blocks are exactly those of the open level, at rest. -/
theorem ends_open :
    observe (rules.runSchedule (schedule.take 6) covered) =
        [lowerState .up 0, upperState 0, .redstoneLamp ⟨true⟩] ∧
      observe (rules.runSchedule (schedule.take 9) covered) =
        [lowerState .up 0, upperState 0, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule schedule covered).world = «open».world ∧
      (rules.runSchedule schedule covered).Quiescent ∧
      (rules.runSchedule schedule covered).overflow = false := by
  rw [state_run_6, state_run_9, state_run]
  circuit_decide

assert_standard_axioms ends_open

/-- **Setting the block cuts the wire.** With the lever off, a stone block is set above the
lower dust of the open level before game tick 1: in that game tick the blocks are those of the
covered level, and after two game ticks the level is the covered level itself, two game ticks
older. So the covered level is not only a state the game can be in, it is the state the game
reaches. -/
theorem set_cuts :
    (rules.runSchedule (coverSchedule.take 1) «open»).world = covered.world ∧
      (rules.runSchedule (coverSchedule.take 1) «open»).overflow = false ∧
      rules.runSchedule coverSchedule «open» = covered.advance 2 := by
  rw [shut_run_1, shut_run]
  exact ⟨by circuit_decide, by circuit_decide, Level.eq_of_beqBlocks (by circuit_decide)⟩

assert_standard_axioms set_cuts

/-- **Setting the block cuts a wire that carries power.** The lever of the open level is
switched on before game tick 1, and the upper dust has power 14. The block is set before game
tick 3: in that game tick the lower dust no longer connects up the block and keeps its power
15, and the upper dust is a cross without power. The lamp goes dark after game tick 6, and the
blocks are then those of the covered level with its lever on, at rest. -/
theorem set_cuts_powered :
    observe (rules.runSchedule (coverOnSchedule.take 2) «open») =
        [lowerState .up 15, upperState 14, .redstoneLamp ⟨true⟩] ∧
      (rules.runSchedule (coverOnSchedule.take 3) «open»).blockAt cover = .plain .stone ∧
      observe (rules.runSchedule (coverOnSchedule.take 3) «open») =
        [lowerState .side 15, upperCut, .redstoneLamp ⟨true⟩] ∧
      observe (rules.runSchedule (coverOnSchedule.take 5) «open») =
        [lowerState .side 15, upperCut, .redstoneLamp ⟨true⟩] ∧
      observe (rules.runSchedule (coverOnSchedule.take 6) «open») =
        [lowerState .side 15, upperCut, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule coverOnSchedule «open»).world =
        (rules.runSchedule (schedule.take 2) covered).world ∧
      (rules.runSchedule coverOnSchedule «open»).Quiescent ∧
      (rules.runSchedule coverOnSchedule «open»).overflow = false := by
  rw [shutOn_run_2, shutOn_run_3, shutOn_run_5, shutOn_run_6, shutOn_run, state_run_2]
  circuit_decide

assert_standard_axioms set_cuts_powered

/-- **The lamp directly behind the upper dust.** The variant as built is at rest. With the
lever on the upper dust has no power and the lamp is dark; the block is destroyed before game
tick 3, and in that game tick the upper dust becomes a line with power 14 and the lamp, which
it now points into, is lit. -/
theorem restored_near :
    coveredNear.Quiescent ∧
      (rules.runSchedule (nearSchedule.take 2) coveredNear).blocksAt [lower, upper, nearLamp] =
        [lowerState .side 15, upperCut, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule (nearSchedule.take 3) coveredNear).blockAt cover = .AIR ∧
      (rules.runSchedule (nearSchedule.take 3) coveredNear).blocksAt [lower, upper, nearLamp] =
        [lowerState .up 15, upperState 14, .redstoneLamp ⟨true⟩] ∧
      (rules.runSchedule nearSchedule coveredNear).blocksAt [lower, upper, nearLamp] =
        [lowerState .up 15, upperState 14, .redstoneLamp ⟨true⟩] ∧
      (rules.runSchedule nearSchedule coveredNear).overflow = false := by
  rw [near_run_2, near_run_3, near_run]
  circuit_decide

assert_standard_axioms restored_near

end Redstone.Theorems.Wire.DiagonalCut
