import RedstoneProps.ItemSorterSortsUntilChestFull.Basic

/-! The item sorter: the first round, from the sorter that was never given an item
(`ItemSorter.idleSorter`, game time zero, fresh hoppers) to `canon 1`. -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter that was never given an item, with the first item in the line. -/
def start_0 : Level := feedIn idleSorter

checkpoints round0 := roundSchedule from start_0

/-- **The first item**: after it the sorter is `canon 1`, and shows what `Shows` says. -/
theorem first_round : process 1 = canon 1 ∧ Shows (canon 1) 1 := by
  refine ⟨?_, Shows.of_shows (by circuit_decide)⟩
  change rules.runSchedule roundSchedule start_0 = canon 1
  rw [round0_run]
  exact Level.eq_of_beqBlocks (by circuit_decide)

assert_standard_axioms first_round

end Redstone.Exhaustive.ItemSorter
