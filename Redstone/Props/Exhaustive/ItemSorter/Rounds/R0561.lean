import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `561 ≤ n < 577` (`rounds_561`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 561 items, with the next item in the line. -/
def start_561 : Level := feedIn (canon 561)

checkpoints round561 := roundSchedule from start_561

theorem round_561 : Round 561 :=
  round_of_run rfl round561_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 562 items, with the next item in the line. -/
def start_562 : Level := feedIn (canon 562)

checkpoints round562 := roundSchedule from start_562

theorem round_562 : Round 562 :=
  round_of_run rfl round562_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 563 items, with the next item in the line. -/
def start_563 : Level := feedIn (canon 563)

checkpoints round563 := roundSchedule from start_563

theorem round_563 : Round 563 :=
  round_of_run rfl round563_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 564 items, with the next item in the line. -/
def start_564 : Level := feedIn (canon 564)

checkpoints round564 := roundSchedule from start_564

theorem round_564 : Round 564 :=
  round_of_run rfl round564_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 565 items, with the next item in the line. -/
def start_565 : Level := feedIn (canon 565)

checkpoints round565 := roundSchedule from start_565

theorem round_565 : Round 565 :=
  round_of_run rfl round565_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 566 items, with the next item in the line. -/
def start_566 : Level := feedIn (canon 566)

checkpoints round566 := roundSchedule from start_566

theorem round_566 : Round 566 :=
  round_of_run rfl round566_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 567 items, with the next item in the line. -/
def start_567 : Level := feedIn (canon 567)

checkpoints round567 := roundSchedule from start_567

theorem round_567 : Round 567 :=
  round_of_run rfl round567_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 568 items, with the next item in the line. -/
def start_568 : Level := feedIn (canon 568)

checkpoints round568 := roundSchedule from start_568

theorem round_568 : Round 568 :=
  round_of_run rfl round568_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 569 items, with the next item in the line. -/
def start_569 : Level := feedIn (canon 569)

checkpoints round569 := roundSchedule from start_569

theorem round_569 : Round 569 :=
  round_of_run rfl round569_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 570 items, with the next item in the line. -/
def start_570 : Level := feedIn (canon 570)

checkpoints round570 := roundSchedule from start_570

theorem round_570 : Round 570 :=
  round_of_run rfl round570_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 571 items, with the next item in the line. -/
def start_571 : Level := feedIn (canon 571)

checkpoints round571 := roundSchedule from start_571

theorem round_571 : Round 571 :=
  round_of_run rfl round571_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 572 items, with the next item in the line. -/
def start_572 : Level := feedIn (canon 572)

checkpoints round572 := roundSchedule from start_572

theorem round_572 : Round 572 :=
  round_of_run rfl round572_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 573 items, with the next item in the line. -/
def start_573 : Level := feedIn (canon 573)

checkpoints round573 := roundSchedule from start_573

theorem round_573 : Round 573 :=
  round_of_run rfl round573_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 574 items, with the next item in the line. -/
def start_574 : Level := feedIn (canon 574)

checkpoints round574 := roundSchedule from start_574

theorem round_574 : Round 574 :=
  round_of_run rfl round574_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 575 items, with the next item in the line. -/
def start_575 : Level := feedIn (canon 575)

checkpoints round575 := roundSchedule from start_575

theorem round_575 : Round 575 :=
  round_of_run rfl round575_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 576 items, with the next item in the line. -/
def start_576 : Level := feedIn (canon 576)

checkpoints round576 := roundSchedule from start_576

theorem round_576 : Round 576 :=
  round_of_run rfl round576_run (by circuit_decide) (by circuit_decide)

theorem rounds_561 (n : ℕ) (h1 : 561 ≤ n) (h2 : n < 577) : Round n := by
  interval_cases n
  exacts [
    round_561, round_562, round_563, round_564, round_565, round_566, round_567, round_568,
    round_569, round_570, round_571, round_572, round_573, round_574, round_575, round_576]

assert_standard_axioms rounds_561

end Redstone.Exhaustive.ItemSorter
