import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `529 ≤ n < 545` (`rounds_529`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 529 items, with the next item in the line. -/
def start_529 : Level := feedIn (canon 529)

checkpoints round529 := roundSchedule from start_529

theorem round_529 : Round 529 :=
  round_of_run rfl round529_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 530 items, with the next item in the line. -/
def start_530 : Level := feedIn (canon 530)

checkpoints round530 := roundSchedule from start_530

theorem round_530 : Round 530 :=
  round_of_run rfl round530_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 531 items, with the next item in the line. -/
def start_531 : Level := feedIn (canon 531)

checkpoints round531 := roundSchedule from start_531

theorem round_531 : Round 531 :=
  round_of_run rfl round531_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 532 items, with the next item in the line. -/
def start_532 : Level := feedIn (canon 532)

checkpoints round532 := roundSchedule from start_532

theorem round_532 : Round 532 :=
  round_of_run rfl round532_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 533 items, with the next item in the line. -/
def start_533 : Level := feedIn (canon 533)

checkpoints round533 := roundSchedule from start_533

theorem round_533 : Round 533 :=
  round_of_run rfl round533_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 534 items, with the next item in the line. -/
def start_534 : Level := feedIn (canon 534)

checkpoints round534 := roundSchedule from start_534

theorem round_534 : Round 534 :=
  round_of_run rfl round534_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 535 items, with the next item in the line. -/
def start_535 : Level := feedIn (canon 535)

checkpoints round535 := roundSchedule from start_535

theorem round_535 : Round 535 :=
  round_of_run rfl round535_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 536 items, with the next item in the line. -/
def start_536 : Level := feedIn (canon 536)

checkpoints round536 := roundSchedule from start_536

theorem round_536 : Round 536 :=
  round_of_run rfl round536_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 537 items, with the next item in the line. -/
def start_537 : Level := feedIn (canon 537)

checkpoints round537 := roundSchedule from start_537

theorem round_537 : Round 537 :=
  round_of_run rfl round537_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 538 items, with the next item in the line. -/
def start_538 : Level := feedIn (canon 538)

checkpoints round538 := roundSchedule from start_538

theorem round_538 : Round 538 :=
  round_of_run rfl round538_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 539 items, with the next item in the line. -/
def start_539 : Level := feedIn (canon 539)

checkpoints round539 := roundSchedule from start_539

theorem round_539 : Round 539 :=
  round_of_run rfl round539_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 540 items, with the next item in the line. -/
def start_540 : Level := feedIn (canon 540)

checkpoints round540 := roundSchedule from start_540

theorem round_540 : Round 540 :=
  round_of_run rfl round540_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 541 items, with the next item in the line. -/
def start_541 : Level := feedIn (canon 541)

checkpoints round541 := roundSchedule from start_541

theorem round_541 : Round 541 :=
  round_of_run rfl round541_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 542 items, with the next item in the line. -/
def start_542 : Level := feedIn (canon 542)

checkpoints round542 := roundSchedule from start_542

theorem round_542 : Round 542 :=
  round_of_run rfl round542_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 543 items, with the next item in the line. -/
def start_543 : Level := feedIn (canon 543)

checkpoints round543 := roundSchedule from start_543

theorem round_543 : Round 543 :=
  round_of_run rfl round543_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 544 items, with the next item in the line. -/
def start_544 : Level := feedIn (canon 544)

checkpoints round544 := roundSchedule from start_544

theorem round_544 : Round 544 :=
  round_of_run rfl round544_run (by circuit_decide) (by circuit_decide)

theorem rounds_529 (n : ℕ) (h1 : 529 ≤ n) (h2 : n < 545) : Round n := by
  interval_cases n
  exacts [
    round_529, round_530, round_531, round_532, round_533, round_534, round_535, round_536,
    round_537, round_538, round_539, round_540, round_541, round_542, round_543, round_544]

assert_standard_axioms rounds_529

end Redstone.Exhaustive.ItemSorter
