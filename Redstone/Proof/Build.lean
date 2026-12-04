import Redstone.Mechanics.Dispatch
import Redstone.Mechanics.Input
import Redstone.Proof.Axioms

/-!
# Building the level of a circuit, and what to observe in it

`Level.ofCells` builds a level from a list of blocks. It is a *raw load*, as the test harness
loads a scenario: the blocks are put in place without any reaction, at game time zero, with
nothing scheduled. A theorem about such a level says what happens from there; whether the
level is at rest to begin with is a separate fact (`Level.Quiescent`, or an idle tick that
leaves the blocks alone).

The observations are the decidable facts a theorem states about a level: the block at a
position (`Level.blockAt`, `Level.blocksAt`), the signal a position receives (`Level.powered`,
`Level.signalTo`, `Level.emits`), the scheduled ticks relative to the game time
(`Level.pending`), the block entity (`l.blockEntities p`, `Level.itemCount`), and that the
model did not hit one of its bounds (`l.overflow = false`, which every theorem should state).
Two observations are about the whole level: the cells that hold a block (`Level.occupied`), and
that two levels have the same blocks and block entities (`Level.SameBlocks`, decidable), which
is how "the contraption is back where it started" is said when the clocks have moved on.

A reader of one block's state is `Option`-valued: `Level.dustPower` and `Level.itemCount` are
`none` when the dust or the hopper is not there. So a statement that something is off or empty
(`some 0`) cannot hold of a level from which the block has gone, and no theorem has to say in
addition that the block is in its place. The readers the theorem files define follow the same
rule.

Write block states with their constructors (`.lever ⟨.floor, .north, false⟩`) or with
`blk% "minecraft:lever[...]"` (`Redstone.Proof.Tactic`), never with `Block.parse?`: parsing is
string processing, which the kernel does slowly.

Left out: entities. A level built here has none.
-/

namespace Redstone

namespace Level

/-- The entries of a list of cells that are not replaced by a later entry for the same
position, in order. -/
def lastCells : List (Pos × Block) → List (Pos × Block)
  | [] => []
  | c :: cs => if cs.any (·.1 == c.1) then lastCells cs else c :: lastCells cs

/-- The level with the given blocks and nothing else, at game time zero: a raw load.

A later entry of `cells` for the same position replaces an earlier one. Every block that has a
block entity gets a fresh one (`BehaviourOf.newBlockEntity`), unless `blockEntities` gives one
for its position; an entry of `blockEntities` at a position whose block has no block entity is
ignored. The block entities that the game ticks (`BehaviourOf.ticksBlockEntity`, a hopper for
instance) are ticked in the order in which their blocks are listed. `lightWorld` is set to the
blocks, as it is after any game tick. -/
def ofCells (cells : List (Pos × Block)) (blockEntities : List (Pos × BlockEntity) := []) :
    Level :=
  let cells := lastCells cells
  let world := World.ofList cells
  let fresh := cells.filterMap fun c => (rules.block c.2).newBlockEntity.map fun be => (c.1, be)
  let given := blockEntities.filter fun e => (world.blockAt e.1).hasBlockEntity
  { Level.empty with
    world
    lightWorld := world
    blockEntities := PosMap.ofList (fresh ++ given)
    blockEntityTickers := (cells.filter fun c => (rules.block c.2).ticksBlockEntity).map (·.1) }

/-- The blocks at the positions `ps`, in order. -/
def blocksAt (l : Level) (ps : List Pos) : List Block := ps.map l.blockAt

/-- `hasNeighborSignal(pos)` under the rules of the game: some neighbour of `p` gives it a
signal. -/
def powered (l : Level) (p : Pos) : Bool := l.hasNeighborSignalAt (rules.env maxDepth) p

/-- `getBestNeighborSignal(pos)` under the rules of the game: the strongest signal a neighbour
gives to `p`. -/
def signalTo (l : Level) (p : Pos) : ℕ := l.bestNeighborSignalAt (rules.env maxDepth) p

/-- `getSignal(pos, direction)` under the rules of the game: the signal the block at `p` gives
to its neighbour in the direction opposite to `d`. -/
def emits (l : Level) (p : Pos) (d : Direction) : ℕ := l.signalAt (rules.env maxDepth) p d

/-- The power of the redstone dust at `p`; `none` if there is no dust, so that a statement
that the dust is off (`some 0`) also says that it is there. -/
def dustPower (l : Level) (p : Pos) : Option ℕ :=
  match l.blockAt p with
  | .redstoneWire w => some w.power.val
  | _ => none

/-- The scheduled block ticks in the order in which they will run, with the number of game
ticks until each is due instead of its absolute time. A tick with delay `d` runs in the `d`-th
game tick from now (one that is overdue has delay zero and runs in the next). -/
def pending (l : Level) : List (Pos × BlockId × ℕ × TickPriority) :=
  (ScheduledTickOf.sortTicks l.ticks).map fun t =>
    (t.pos, t.block, t.trigger - l.gameTime, t.priority)

/-- The number of items in the hopper at `p`; `none` if there is no hopper block entity, so
that a statement that the hopper is empty (`some 0`) also says that it is there. -/
def itemCount (l : Level) (p : Pos) : Option ℕ :=
  match l.blockEntities p with
  | some (.hopper d) => some (d.items.map (·.count)).sum
  | _ => none

/-- The cells of the level that hold a block. -/
def occupied (l : Level) : List Pos := l.world.toList.map (·.1)

/-- The occupied cells are the cells that do not hold air. -/
theorem mem_occupied {l : Level} {p : Pos} : p ∈ l.occupied ↔ l.blockAt p ≠ .AIR := by
  constructor
  · intro h
    obtain ⟨⟨q, b⟩, hmem, rfl⟩ := List.mem_map.1 h
    obtain ⟨hb, hne⟩ := (l.world.mem_toList_iff q b).1 hmem
    exact fun h' => hne (hb ▸ h')
  · intro h
    exact List.mem_map.2 ⟨(p, l.blockAt p), (l.world.mem_toList_iff p _).2 ⟨rfl, h⟩, rfl⟩

assert_standard_axioms mem_occupied

/-- The two levels have the same blocks and the same block entities. -/
def SameBlocks (a b : Level) : Prop := a.world = b.world ∧ a.blockEntities = b.blockEntities

instance (a b : Level) : Decidable (a.SameBlocks b) := inferInstanceAs (Decidable (_ ∧ _))

theorem SameBlocks.blockAt_eq {a b : Level} (h : a.SameBlocks b) (p : Pos) :
    a.blockAt p = b.blockAt p := by
  unfold Level.blockAt
  rw [h.1]

assert_standard_axioms SameBlocks.blockAt_eq

end Level

-- The lemmas about the entries of a map that `mem_occupied` rests on are in
-- `Redstone/Basic/PosMap.lean` and `Redstone/World/Basic.lean`, which do not have the guard.
assert_standard_axioms Trie.mem_toList_iff
assert_standard_axioms PosMap.mem_toList_iff
assert_standard_axioms World.mem_toList_iff

end Redstone
