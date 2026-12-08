import Redstone.World.Level
import RedstoneProps.QuiescentLevelStaysForever.Axioms

/-!
# What is observed of a level

The observations of a level that the specifications of piston doors are written in: a level is *quiescent* when nothing in it is waiting to happen
(`Level.Quiescent`), the cells that hold a block (`Level.occupied`), and two levels with the
same blocks (`Level.SameBlocks`). What follows from rest (a quiescent level stays as it is for
ever) is proved in `formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever.lean`; the other
observations of a circuit are in
`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever/Build.lean`.
-/

namespace Redstone

namespace Level


/-- Nothing in the level is waiting to happen. See `Quiescent`. -/
def quiescent (l : Level) : Bool :=
  decide (l.ticks = []) && decide (l.ticksToRun = []) && decide (l.fluidTicks = []) &&
  decide (l.fluidTicksToRun = []) && decide (l.blockEvents = []) && l.entities.isEmpty &&
  decide (l.blockEntityTickers = []) && decide (l.pendingBlockEntityTickers = []) &&
  decide (l.tickedBlockEntities = []) && decide (l.handlingTick = false) &&
  decide (l.tickingBlockEntities = false) && decide (l.randomTickSpeed = 0) &&
  decide (l.updateStack = []) && decide (l.lightWorld = l.world)

/-- The level is at rest between two game ticks: no scheduled block or fluid tick, no block
event, no entity, no ticking block entity, no pending neighbour update, no random ticks, and
the light engine has seen the blocks as they are. -/
def Quiescent (l : Level) : Prop := l.quiescent = true

instance (l : Level) : Decidable l.Quiescent := inferInstanceAs (Decidable (_ = true))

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
-- `formal/Redstone/Redstone/Basic/PosMap.lean` and `formal/Redstone/Redstone/World/Basic.lean`,
-- which do not have the guard.
assert_standard_axioms Trie.mem_toList_iff
assert_standard_axioms PosMap.mem_toList_iff
assert_standard_axioms World.mem_toList_iff

end Redstone
