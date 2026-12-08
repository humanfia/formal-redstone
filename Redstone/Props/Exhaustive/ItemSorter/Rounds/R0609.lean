import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `609 ≤ n < 625` (`rounds_609`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 609 items, with the next item in the line. -/
def start_609 : Level := feedIn (canon 609)

checkpoints round609 := roundSchedule from start_609

theorem round_609 : Round 609 :=
  round_of_run rfl round609_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 610 items, with the next item in the line. -/
def start_610 : Level := feedIn (canon 610)

checkpoints round610 := roundSchedule from start_610

theorem round_610 : Round 610 :=
  round_of_run rfl round610_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 611 items, with the next item in the line. -/
def start_611 : Level := feedIn (canon 611)

checkpoints round611 := roundSchedule from start_611

theorem round_611 : Round 611 :=
  round_of_run rfl round611_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 612 items, with the next item in the line. -/
def start_612 : Level := feedIn (canon 612)

checkpoints round612 := roundSchedule from start_612

theorem round_612 : Round 612 :=
  round_of_run rfl round612_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 613 items, with the next item in the line. -/
def start_613 : Level := feedIn (canon 613)

checkpoints round613 := roundSchedule from start_613

theorem round_613 : Round 613 :=
  round_of_run rfl round613_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 614 items, with the next item in the line. -/
def start_614 : Level := feedIn (canon 614)

checkpoints round614 := roundSchedule from start_614

theorem round_614 : Round 614 :=
  round_of_run rfl round614_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 615 items, with the next item in the line. -/
def start_615 : Level := feedIn (canon 615)

checkpoints round615 := roundSchedule from start_615

theorem round_615 : Round 615 :=
  round_of_run rfl round615_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 616 items, with the next item in the line. -/
def start_616 : Level := feedIn (canon 616)

checkpoints round616 := roundSchedule from start_616

theorem round_616 : Round 616 :=
  round_of_run rfl round616_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 617 items, with the next item in the line. -/
def start_617 : Level := feedIn (canon 617)

checkpoints round617 := roundSchedule from start_617

theorem round_617 : Round 617 :=
  round_of_run rfl round617_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 618 items, with the next item in the line. -/
def start_618 : Level := feedIn (canon 618)

checkpoints round618 := roundSchedule from start_618

theorem round_618 : Round 618 :=
  round_of_run rfl round618_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 619 items, with the next item in the line. -/
def start_619 : Level := feedIn (canon 619)

checkpoints round619 := roundSchedule from start_619

theorem round_619 : Round 619 :=
  round_of_run rfl round619_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 620 items, with the next item in the line. -/
def start_620 : Level := feedIn (canon 620)

checkpoints round620 := roundSchedule from start_620

theorem round_620 : Round 620 :=
  round_of_run rfl round620_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 621 items, with the next item in the line. -/
def start_621 : Level := feedIn (canon 621)

checkpoints round621 := roundSchedule from start_621

theorem round_621 : Round 621 :=
  round_of_run rfl round621_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 622 items, with the next item in the line. -/
def start_622 : Level := feedIn (canon 622)

checkpoints round622 := roundSchedule from start_622

theorem round_622 : Round 622 :=
  round_of_run rfl round622_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 623 items, with the next item in the line. -/
def start_623 : Level := feedIn (canon 623)

checkpoints round623 := roundSchedule from start_623

theorem round_623 : Round 623 :=
  round_of_run rfl round623_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 624 items, with the next item in the line. -/
def start_624 : Level := feedIn (canon 624)

checkpoints round624 := roundSchedule from start_624

theorem round_624 : Round 624 :=
  round_of_run rfl round624_run (by circuit_decide) (by circuit_decide)

theorem rounds_609 (n : ℕ) (h1 : 609 ≤ n) (h2 : n < 625) : Round n := by
  interval_cases n
  exacts [
    round_609, round_610, round_611, round_612, round_613, round_614, round_615, round_616,
    round_617, round_618, round_619, round_620, round_621, round_622, round_623, round_624]

assert_standard_axioms rounds_609

end Redstone.Exhaustive.ItemSorter
