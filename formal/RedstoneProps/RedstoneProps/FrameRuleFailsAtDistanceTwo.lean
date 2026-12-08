import RedstoneProps.QuiescentLevelStaysForever.Circuit
import RedstoneProps.ShiftInvariance.Basic

/-!
# A frame rule for independent regions: what it says, where it fails, what is known

A proved circuit is a theorem about one level. A *frame rule* would let a theorem about a part
be used inside a larger level: if the blocks of a level fall into two regions so far apart that
nothing one region does can be seen by the other, a game tick of the whole level should do to
each region what it does to that region alone. This file states that rule precisely
(`FrameConjecture`), proves that it is **false at Chebyshev distance 2** (`not_frameConjecture_one`,
a concrete level checked by the kernel, and recorded on the real server as
`conformance/data/scenarios/frame`), checks it on a concrete level at distance 3 (`far_agrees`,
`far_agrees_for_ever`), and shows that the rule cannot be stated as an equation of levels
(`far_not_literal`). The rule itself is **not proved**; the last section says why, and what it
would and would not give.

## The statement

`FrameConjecture r` is about two lists of cells `cA` and `cB` and two schedules `sA` and `sB`
of the same length, played together on the level built from both lists (`Level.ofCells (cA ++ cB)`,
the inputs of `sA` before those of `sB` in every game tick: `Schedule.merge`). It asks:

* every block is of the class `Frame.allowed`: the blocks without properties that
  `ShiftInvariant.plainOK` allows (air, stone and the other solid blocks of circuits, the block
  of redstone), pillars, glazed terracotta and hay bales, redstone dust, repeaters, comparators,
  redstone torches, observers, redstone lamps and levers. No pistons (they move blocks across
  any distance), no block with an inventory, nothing that reads entities, fluids or the time;
* every cell of `cA` is more than `r` blocks from every cell of `cB` in the Chebyshev distance
  (`Pos.chebyshev`, the largest of the three coordinate differences);
* every input of `sA` uses a block of `cA`, every input of `sB` one of `cB` (`Schedule.usesOnly`);
* the bounds of the model are not reached: at most `Level.maxScheduledTicksPerTick` cells (a
  cell holds at most one waiting scheduled tick, so the 65536 ticks a game tick collects are
  never cut short by the other region), and no `Level.overflow` in the run of the whole level;

and concludes that every cell of `cA` holds, after the run, the block it holds after the run
of `sA` on `cA` alone, and every cell of `cB` the block it holds after the run of `sB` on `cB`
alone. (Both are stated: the inputs of `sA` come first in every game tick, so the statement is
not symmetric in its letters.)

Only blocks are compared. The levels themselves differ, and must: the scheduled ticks of both
regions are drawn from one counter (`Level.subTickCount`), so a tick of one region carries
another order number in the whole level than alone (`far_not_literal`), and the two regions
share one random number generator, one list of torch toggles (`Level.recentTorchToggles`) and
one neighbour-update stack. A frame rule that holds is therefore a statement about what is
observed, or an equation *up to a relabelling* of these queues: the scheduled ticks of the
whole level, restricted to one region, are those of the region alone with order numbers changed
by a strictly increasing map. Order numbers are only ever compared with each other
(`ScheduledTickOf.dueInOrder`), so such a relabelling is invisible to the blocks of the region.

## Why the distance must be more than 2

`not_frameConjecture_one`: the rule is false for `r = 1`, that is, for regions at Chebyshev
distance 2. Region A is a redstone lamp that is off and a lever that is on beside it: a state
that is not at rest (the lamp should be lit), as a raw load, a structure or a `set` with flags
that skip updates leave it, and as the real server keeps it until something updates the lamp
(`conformance/data/scenarios/frame/frame-close-part.json`). Region B is a lever and one piece of
dust two blocks west of the lamp. Using B's lever powers the dust; dust that changes its power sends
neighbour updates to the neighbours of its six neighbours (`Dust.updatePowerStrength`), two
blocks away, which is where the lamp is. The lamp notices its powered neighbour and turns on
(`close_union_lit`); alone, it is never lit (`close_part_dark`). The real server agrees
(`conformance/data/scenarios/frame/frame-close-union.json`).

So distance 2 is too close for levels that are not at rest. The reach is the largest one of
the class: every neighbour or shape update is sent by the reaction of a cell, around a position
at most one block from that cell (dust around itself and its six neighbours, a diode or an
observer around the block at its output, a lever around the block it is attached to), so it
reaches blocks at most two blocks from the cell; and a reaction of these blocks reads at most
one block beyond a cell of its own region (dust reads the block above or below a neighbour, a
comparator reads behind a conductor that is a cell of its region). On that analysis of the code
`FrameConjecture 2` (distance 3 or more) is true. It is not proved.

## Evidence at distance 3

The level `far` is two independent circuits three blocks apart: in region A a lever, a piece
of dust, a repeater of delay 1 and a lamp; in region B a lever, a repeater of delay 2 and a
lamp. Both levers are used before game tick 1. `far_agrees`: after each of the eight game ticks,
the blocks of each region are those of the region run alone (`farA`, `farB`); and
`far_agrees_for_ever`: they stay so for ever, since all three levels are then at rest. The
three runs are recorded on the real server (`conformance/data/scenarios/frame/frame-far-*.json`).
This is one instance, checked by evaluation; it proves nothing about other levels.

## Why the rule is not proved here

A proof has two parts, and each is about the size of
`formal/RedstoneProps/RedstoneProps/ShiftInvariance`:

* **Locality**, for every reaction of every block of the class and for every step of the
  engine a reaction can reach (`setBlock` and its hooks, the neighbour updater, the shape
  updates, the scheduled ticks): a bound on the positions it reads and writes, as a relation
  between two levels that agree near the block. `ShiftInvariant` proves for the same blocks
  that every reaction commutes with one *map* (the time shift); locality is a *relation* that
  must be carried through every `bind` of the model, with the region as a parameter, and none of
  its lemmas can be reused as they stand.
* **Interleaving**: the scheduled ticks, block events and the update stack of the whole level
  are an interleaving of those of the two regions. Running them is running one region's
  reactions between the other's, each of which, by locality, leaves the other region and its
  queue entries alone. This is a simulation argument over the loops of a game tick
  (`runScheduledTicks`, `runBlockEventsLoop`, `runUpdatesLoop`), whose numbers of iterations
  differ between the whole level and each part, with the order numbers relabelled as above.

Neither is written. What the rule is used for therefore stays out of reach:

* **The 4-bit adder from proved full adders**
  (`formal/RedstoneProps/RedstoneProps/FourBitAdderAdds/FourBitAdderCells.lean`). Even a proved
  frame rule would not give it: the four full adders of a ripple-carry adder are not independent
  regions, since the carry of each is the input of the next. Composing them
  needs an *assume-guarantee* rule (a cell with an input wire whose signal follows a given
  history behaves as the cell with a lever does), which is a frame rule for regions that share
  a wire, and a stronger statement than the one here. The adder's 512 rows are proved, if at
  all, by evaluation of the whole level.
* Whole-delay lemmas for every length: a chain of `n` repeaters delivers its edge after
  `2 * Σ delay` game ticks. `formal/RedstoneProps/RedstoneProps/RepeaterChainOfAnyLengthDelays.lean`
  and `formal/RedstoneProps/RedstoneProps/DustLineSettlesFifteenMinusDistance.lean` prove what can
  be proved without the rule, for every `n`: the states of rest of a chain and of a line of dust.

The degenerate case that needs nothing is in
`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever/Translate.lean`: a level at rest does
nothing, wherever it is and whatever is around it.
-/

set_option Elab.async false

namespace Redstone

namespace Pos

/-- The Chebyshev distance: the largest of the three coordinate differences. Two positions at
distance 1 touch at a face, an edge or a corner. -/
def chebyshev (p q : Pos) : ℕ :=
  max (max (p.x - q.x).natAbs (p.y - q.y).natAbs) (p.z - q.z).natAbs

end Pos

namespace Schedule

/-- Two schedules played together: in each game tick the inputs of the first, then those of the
second. A schedule that is shorter is continued with game ticks without input. -/
def merge : Schedule → Schedule → Schedule
  | [], t => t
  | s, [] => s
  | a :: s, b :: t => (a ++ b) :: merge s t

/-- Every input of the schedule uses a block at one of the positions `ps` (with an empty
hand); no block is set or destroyed and no entity added. -/
def usesOnly (s : Schedule) (ps : List Pos) : Bool :=
  s.all fun is => is.all fun
    | .use p _ => ps.contains p
    | _ => false

end Schedule

namespace Frame

/-- The blocks of the frame rule: the solid blocks and the redstone components whose reactions
reach at most two blocks from where they are (see the top of the file). -/
def allowed : Block → Bool
  | .plain i => ShiftInvariant.plainOK i
  | .rotatedPillar _ _ | .glazedTerracotta _ _ | .hay _ => true
  | .redstoneWire _ | .repeater _ | .comparator _ | .redstoneTorch _ | .redstoneWallTorch _ => true
  | .observer _ | .redstoneLamp _ | .lever _ => true
  | _ => false

/-- Inventory of fresh block entities when the admissible registry IDs are loaded in their
default states. The comparator is the only such ID in Java Edition 26.3. -/
theorem fresh_block_entity_ids :
    (BlockId.all.filter fun id =>
      allowed (Block.default id) && ((rules.block (Block.default id)).newBlockEntity).isSome) =
      [.comparator] := by
  circuit_decide

assert_standard_axioms fresh_block_entity_ids

end Frame

/-- Independence of the two given runs under the hypotheses of the frame rule. -/
def FrameAgreement (r : ℕ) (cA cB : List (Pos × Block)) (sA sB : Schedule) : Prop :=
    (cA ++ cB).all (fun c => Frame.allowed c.2) = true →
    (cA.all fun a => cB.all fun b => decide (r < a.1.chebyshev b.1)) = true →
    sA.usesOnly (cA.map (·.1)) = true →
    sB.usesOnly (cB.map (·.1)) = true →
    sA.length = sB.length →
    (cA ++ cB).length ≤ Level.maxScheduledTicksPerTick →
    (rules.runSchedule (sA.merge sB) (.ofCells (cA ++ cB))).overflow = false →
    (∀ p ∈ cA.map (·.1),
      (rules.runSchedule (sA.merge sB) (.ofCells (cA ++ cB))).blockAt p =
        (rules.runSchedule sA (.ofCells cA)).blockAt p) ∧
    (∀ p ∈ cB.map (·.1),
      (rules.runSchedule (sA.merge sB) (.ofCells (cA ++ cB))).blockAt p =
        (rules.runSchedule sB (.ofCells cB)).blockAt p)

/-- **The frame rule for independent regions, for regions more than `r` blocks apart**: the
blocks of one region, run together with the other, are the blocks of the region run alone.
False for `r = 1` (`not_frameConjecture_one`); conjectured, not proved, for `r = 2`. -/
def FrameConjecture (r : ℕ) : Prop :=
  ∀ cA cB sA sB, FrameAgreement r cA cB sA sB

namespace Frame

/-- A piece of redstone dust without power, in a line from west to east. -/
def wire : Block :=
  blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"

/-- A repeater facing west (its input is to the west) with the given delay, off. -/
def repeaterWest (delay : IntRange 1 4) : Block :=
  .repeater { delay, facing := .west, locked := false, powered := false }

/-! ### Distance 2: the rule fails -/

/-- The lamp of region A of the counterexample. -/
def closeLamp : Pos := ⟨3, 1, 0⟩

/-- The lever of region B of the counterexample. -/
def closeLever : Pos := ⟨0, 1, 0⟩

/-- Region A: a redstone lamp that is off, and east of it a lever that is on, on its block of
stone. The lamp should be lit; nothing has told it. -/
def closeA : List (Pos × Block) :=
  [(closeLamp, .redstoneLamp ⟨false⟩), (⟨4, 0, 0⟩, .plain .stone),
    (⟨4, 1, 0⟩, .lever ⟨.floor, .north, true⟩)]

/-- Region B, two blocks west of the lamp: a lever that is off and a piece of dust east of it,
on a floor of stone. -/
def closeB : List (Pos × Block) :=
  [(⟨0, 0, 0⟩, .plain .stone), (⟨1, 0, 0⟩, .plain .stone),
    (closeLever, .lever ⟨.floor, .north, false⟩), (⟨1, 1, 0⟩, wire)]

/-- Region A alone gets no input: one game tick. -/
def closeSA : Schedule := .idle 1

/-- Region B: the lever is used before game tick 1. -/
def closeSB : Schedule := .first [.use closeLever .up] 1

/-- Both regions together. -/
def closeS : Schedule := closeSA.merge closeSB

/-- Both regions in one level. -/
def close : Level := .ofCells (closeA ++ closeB)

/-- Region A alone. -/
def closePart : Level := .ofCells closeA

checkpoints closeU := closeS from close

checkpoints closeP := closeSA from closePart

/-- In the whole level the lamp is lit after one game tick: the dust that region B powered sent
neighbour updates two blocks away, to the lamp. -/
theorem close_union_lit :
    (rules.runSchedule closeS close).blockAt closeLamp = .redstoneLamp ⟨true⟩ ∧
      (rules.runSchedule closeS close).overflow = false := by
  rw [closeU_run]
  circuit_decide

assert_standard_axioms close_union_lit

/-- Alone, region A is at rest, and its lamp stays off for ever. -/
theorem close_part_dark (n : ℕ) :
    (rules.steps n closePart).blockAt closeLamp = .redstoneLamp ⟨false⟩ := by
  rw [rules.blockAt_steps_of_quiescent (by circuit_decide)]
  circuit_decide

assert_standard_axioms close_part_dark

/-- **The frame rule is false for regions at Chebyshev distance 2**, even for the blocks of the
class: a lamp that is not at rest is woken by the neighbour updates of dust two blocks away. -/
theorem not_frameConjecture_one : ¬ FrameConjecture 1 := by
  intro h
  have hA := (h closeA closeB closeSA closeSB (by decide) (by decide) (by decide) (by decide) rfl
    (by decide) close_union_lit.2).1 closeLamp (by decide)
  rw [show closeSA.merge closeSB = closeS from rfl, show Level.ofCells (closeA ++ closeB) = close
    from rfl, show Level.ofCells closeA = closePart from rfl, closeU_run, closeP_run] at hA
  exact absurd hA (by circuit_decide)

assert_standard_axioms not_frameConjecture_one

/-! ### Distance 3: one instance where it holds -/

/-- Region A: a lever, a piece of dust, a repeater of delay 1 and a lamp in a row from west to
east, on a floor of stone, at `z = 0`. -/
def farA : List (Pos × Block) :=
  [(⟨0, 0, 0⟩, .plain .stone), (⟨1, 0, 0⟩, .plain .stone), (⟨2, 0, 0⟩, .plain .stone),
    (⟨3, 0, 0⟩, .plain .stone), (⟨0, 1, 0⟩, .lever ⟨.floor, .north, false⟩),
    (⟨1, 1, 0⟩, wire), (⟨2, 1, 0⟩, repeaterWest ⟨1, by decide, by decide⟩),
    (⟨3, 1, 0⟩, .redstoneLamp ⟨false⟩)]

/-- Region B, three blocks south: a lever, a repeater of delay 2 and a lamp, on a floor of
stone, at `z = 3`. -/
def farB : List (Pos × Block) :=
  [(⟨0, 0, 3⟩, .plain .stone), (⟨1, 0, 3⟩, .plain .stone), (⟨2, 0, 3⟩, .plain .stone),
    (⟨0, 1, 3⟩, .lever ⟨.floor, .north, false⟩),
    (⟨1, 1, 3⟩, repeaterWest ⟨2, by decide, by decide⟩), (⟨2, 1, 3⟩, .redstoneLamp ⟨false⟩)]

/-- The positions of region A. -/
def farPosA : List Pos := farA.map (·.1)

/-- The positions of region B. -/
def farPosB : List Pos := farB.map (·.1)

/-- Region A: its lever is used before game tick 1; eight game ticks. -/
def farSA : Schedule := .first [.use ⟨0, 1, 0⟩ .up] 8

/-- Region B: its lever is used before game tick 1; eight game ticks. -/
def farSB : Schedule := .first [.use ⟨0, 1, 3⟩ .up] 8

/-- Both. -/
def farS : Schedule := farSA.merge farSB

/-- Both regions in one level. -/
def far : Level := .ofCells (farA ++ farB)

/-- Region A alone. -/
def farLevelA : Level := .ofCells farA

/-- Region B alone. -/
def farLevelB : Level := .ofCells farB

checkpoints farU := farS from far

checkpoints farRA := farSA from farLevelA

checkpoints farRB := farSB from farLevelB

/-- The hypotheses of `FrameConjecture 2` hold for this instance. -/
theorem far_hypotheses :
    (farA ++ farB).all (fun c => allowed c.2) = true ∧
      (farA.all fun a => farB.all fun b => decide (2 < a.1.chebyshev b.1)) = true ∧
      farSA.usesOnly farPosA = true ∧ farSB.usesOnly farPosB = true ∧
      farSA.length = farSB.length ∧
      (farA ++ farB).length ≤ Level.maxScheduledTicksPerTick ∧
      (rules.runSchedule farS far).overflow = false := by
  rw [farU_run]
  circuit_decide

assert_standard_axioms far_hypotheses

/-- After `k` game ticks the blocks of each region are those of the region run alone. -/
def Agrees (k : ℕ) : Prop :=
  (rules.runSchedule (farS.take k) far).blocksAt farPosA =
      (rules.runSchedule (farSA.take k) farLevelA).blocksAt farPosA ∧
    (rules.runSchedule (farS.take k) far).blocksAt farPosB =
      (rules.runSchedule (farSB.take k) farLevelB).blocksAt farPosB

theorem agrees_1 : Agrees 1 := by
  unfold Agrees; rw [farU_run_1, farRA_run_1, farRB_run_1]; circuit_decide
theorem agrees_2 : Agrees 2 := by
  unfold Agrees; rw [farU_run_2, farRA_run_2, farRB_run_2]; circuit_decide
theorem agrees_3 : Agrees 3 := by
  unfold Agrees; rw [farU_run_3, farRA_run_3, farRB_run_3]; circuit_decide
theorem agrees_4 : Agrees 4 := by
  unfold Agrees; rw [farU_run_4, farRA_run_4, farRB_run_4]; circuit_decide
theorem agrees_5 : Agrees 5 := by
  unfold Agrees; rw [farU_run_5, farRA_run_5, farRB_run_5]; circuit_decide
theorem agrees_6 : Agrees 6 := by
  unfold Agrees; rw [farU_run_6, farRA_run_6, farRB_run_6]; circuit_decide
theorem agrees_7 : Agrees 7 := by
  unfold Agrees; rw [farU_run_7, farRA_run_7, farRB_run_7]; circuit_decide
theorem agrees_8 : Agrees 8 := by
  unfold Agrees; rw [farU_run_8, farRA_run_8, farRB_run_8]; circuit_decide

/-- **At distance 3, game tick by game tick, each region does what it does alone.** -/
theorem far_agrees (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 8) : Agrees k := by
  interval_cases k
  exacts [agrees_1, agrees_2, agrees_3, agrees_4, agrees_5, agrees_6, agrees_7, agrees_8]

assert_standard_axioms far_agrees

/-- The lamps: region A's is lit after game tick 2, region B's after game tick 4. -/
theorem far_lamps :
    (rules.runSchedule (farS.take 1) far).blocksAt [⟨3, 1, 0⟩, ⟨2, 1, 3⟩] =
        [.redstoneLamp ⟨false⟩, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule (farS.take 2) far).blocksAt [⟨3, 1, 0⟩, ⟨2, 1, 3⟩] =
        [.redstoneLamp ⟨true⟩, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule (farS.take 3) far).blocksAt [⟨3, 1, 0⟩, ⟨2, 1, 3⟩] =
        [.redstoneLamp ⟨true⟩, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule (farS.take 4) far).blocksAt [⟨3, 1, 0⟩, ⟨2, 1, 3⟩] =
        [.redstoneLamp ⟨true⟩, .redstoneLamp ⟨true⟩] ∧
      (rules.runSchedule farS far).overflow = false := by
  rw [farU_run_1, farU_run_2, farU_run_3, farU_run_4, farU_run]
  circuit_decide

assert_standard_axioms far_lamps

/-- **And for ever after**: all three levels are at rest after the eighth game tick, so the
blocks of each region stay those of the region alone. -/
theorem far_agrees_for_ever (n : ℕ) :
    (rules.steps n (rules.runSchedule farS far)).blocksAt farPosA =
        (rules.steps n (rules.runSchedule farSA farLevelA)).blocksAt farPosA ∧
      (rules.steps n (rules.runSchedule farS far)).blocksAt farPosB =
        (rules.steps n (rules.runSchedule farSB farLevelB)).blocksAt farPosB := by
  rw [farU_run, farRA_run, farRB_run, rules.steps_of_quiescent (by circuit_decide),
    rules.steps_of_quiescent (by circuit_decide), rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blocksAt_advance]
  circuit_decide

assert_standard_axioms far_agrees_for_ever

/-- **The levels are not those of the parts.** After game tick 1 the repeater of region B
waits for its tick in both runs, due at the same game time with the same priority, but with
order number 1 in the whole level (the repeater of region A drew 0) and 0 alone. -/
theorem far_not_literal :
    ((rules.runSchedule (farS.take 1) far).ticks.filter fun t => t.pos.z == 3) ≠
        (rules.runSchedule (farSB.take 1) farLevelB).ticks ∧
      ((rules.runSchedule (farS.take 1) far).ticks.filter fun t => t.pos.z == 3).map
          (fun t => (t.pos, t.type, t.trigger, t.priority)) =
        (rules.runSchedule (farSB.take 1) farLevelB).ticks.map
          (fun t => (t.pos, t.type, t.trigger, t.priority)) := by
  rw [farU_run_1, farRB_run_1]
  circuit_decide

assert_standard_axioms far_not_literal

end Frame

end Redstone
