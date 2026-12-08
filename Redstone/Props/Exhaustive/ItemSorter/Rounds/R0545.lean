import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `545 ≤ n < 561` (`rounds_545`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 545 items, with the next item in the line. -/
def start_545 : Level := feedIn (canon 545)

checkpoints round545 := roundSchedule from start_545

theorem round_545 : Round 545 :=
  round_of_run rfl round545_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 546 items, with the next item in the line. -/
def start_546 : Level := feedIn (canon 546)

checkpoints round546 := roundSchedule from start_546

theorem round_546 : Round 546 :=
  round_of_run rfl round546_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 547 items, with the next item in the line. -/
def start_547 : Level := feedIn (canon 547)

checkpoints round547 := roundSchedule from start_547

theorem round_547 : Round 547 :=
  round_of_run rfl round547_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 548 items, with the next item in the line. -/
def start_548 : Level := feedIn (canon 548)

checkpoints round548 := roundSchedule from start_548

theorem round_548 : Round 548 :=
  round_of_run rfl round548_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 549 items, with the next item in the line. -/
def start_549 : Level := feedIn (canon 549)

checkpoints round549 := roundSchedule from start_549

theorem round_549 : Round 549 :=
  round_of_run rfl round549_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 550 items, with the next item in the line. -/
def start_550 : Level := feedIn (canon 550)

checkpoints round550 := roundSchedule from start_550

theorem round_550 : Round 550 :=
  round_of_run rfl round550_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 551 items, with the next item in the line. -/
def start_551 : Level := feedIn (canon 551)

checkpoints round551 := roundSchedule from start_551

theorem round_551 : Round 551 :=
  round_of_run rfl round551_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 552 items, with the next item in the line. -/
def start_552 : Level := feedIn (canon 552)

checkpoints round552 := roundSchedule from start_552

theorem round_552 : Round 552 :=
  round_of_run rfl round552_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 553 items, with the next item in the line. -/
def start_553 : Level := feedIn (canon 553)

checkpoints round553 := roundSchedule from start_553

theorem round_553 : Round 553 :=
  round_of_run rfl round553_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 554 items, with the next item in the line. -/
def start_554 : Level := feedIn (canon 554)

checkpoints round554 := roundSchedule from start_554

theorem round_554 : Round 554 :=
  round_of_run rfl round554_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 555 items, with the next item in the line. -/
def start_555 : Level := feedIn (canon 555)

checkpoints round555 := roundSchedule from start_555

theorem round_555 : Round 555 :=
  round_of_run rfl round555_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 556 items, with the next item in the line. -/
def start_556 : Level := feedIn (canon 556)

checkpoints round556 := roundSchedule from start_556

theorem round_556 : Round 556 :=
  round_of_run rfl round556_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 557 items, with the next item in the line. -/
def start_557 : Level := feedIn (canon 557)

checkpoints round557 := roundSchedule from start_557

theorem round_557 : Round 557 :=
  round_of_run rfl round557_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 558 items, with the next item in the line. -/
def start_558 : Level := feedIn (canon 558)

checkpoints round558 := roundSchedule from start_558

theorem round_558 : Round 558 :=
  round_of_run rfl round558_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 559 items, with the next item in the line. -/
def start_559 : Level := feedIn (canon 559)

checkpoints round559 := roundSchedule from start_559

theorem round_559 : Round 559 :=
  round_of_run rfl round559_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 560 items, with the next item in the line. -/
def start_560 : Level := feedIn (canon 560)

checkpoints round560 := roundSchedule from start_560

theorem round_560 : Round 560 :=
  round_of_run rfl round560_run (by circuit_decide) (by circuit_decide)

theorem rounds_545 (n : ℕ) (h1 : 545 ≤ n) (h2 : n < 561) : Round n := by
  interval_cases n
  exacts [
    round_545, round_546, round_547, round_548, round_549, round_550, round_551, round_552,
    round_553, round_554, round_555, round_556, round_557, round_558, round_559, round_560]

assert_standard_axioms rounds_545

end Redstone.Exhaustive.ItemSorter
