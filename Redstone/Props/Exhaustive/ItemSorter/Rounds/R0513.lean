import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `513 ≤ n < 529` (`rounds_513`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 513 items, with the next item in the line. -/
def start_513 : Level := feedIn (canon 513)

checkpoints round513 := roundSchedule from start_513

theorem round_513 : Round 513 :=
  round_of_run rfl round513_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 514 items, with the next item in the line. -/
def start_514 : Level := feedIn (canon 514)

checkpoints round514 := roundSchedule from start_514

theorem round_514 : Round 514 :=
  round_of_run rfl round514_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 515 items, with the next item in the line. -/
def start_515 : Level := feedIn (canon 515)

checkpoints round515 := roundSchedule from start_515

theorem round_515 : Round 515 :=
  round_of_run rfl round515_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 516 items, with the next item in the line. -/
def start_516 : Level := feedIn (canon 516)

checkpoints round516 := roundSchedule from start_516

theorem round_516 : Round 516 :=
  round_of_run rfl round516_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 517 items, with the next item in the line. -/
def start_517 : Level := feedIn (canon 517)

checkpoints round517 := roundSchedule from start_517

theorem round_517 : Round 517 :=
  round_of_run rfl round517_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 518 items, with the next item in the line. -/
def start_518 : Level := feedIn (canon 518)

checkpoints round518 := roundSchedule from start_518

theorem round_518 : Round 518 :=
  round_of_run rfl round518_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 519 items, with the next item in the line. -/
def start_519 : Level := feedIn (canon 519)

checkpoints round519 := roundSchedule from start_519

theorem round_519 : Round 519 :=
  round_of_run rfl round519_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 520 items, with the next item in the line. -/
def start_520 : Level := feedIn (canon 520)

checkpoints round520 := roundSchedule from start_520

theorem round_520 : Round 520 :=
  round_of_run rfl round520_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 521 items, with the next item in the line. -/
def start_521 : Level := feedIn (canon 521)

checkpoints round521 := roundSchedule from start_521

theorem round_521 : Round 521 :=
  round_of_run rfl round521_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 522 items, with the next item in the line. -/
def start_522 : Level := feedIn (canon 522)

checkpoints round522 := roundSchedule from start_522

theorem round_522 : Round 522 :=
  round_of_run rfl round522_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 523 items, with the next item in the line. -/
def start_523 : Level := feedIn (canon 523)

checkpoints round523 := roundSchedule from start_523

theorem round_523 : Round 523 :=
  round_of_run rfl round523_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 524 items, with the next item in the line. -/
def start_524 : Level := feedIn (canon 524)

checkpoints round524 := roundSchedule from start_524

theorem round_524 : Round 524 :=
  round_of_run rfl round524_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 525 items, with the next item in the line. -/
def start_525 : Level := feedIn (canon 525)

checkpoints round525 := roundSchedule from start_525

theorem round_525 : Round 525 :=
  round_of_run rfl round525_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 526 items, with the next item in the line. -/
def start_526 : Level := feedIn (canon 526)

checkpoints round526 := roundSchedule from start_526

theorem round_526 : Round 526 :=
  round_of_run rfl round526_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 527 items, with the next item in the line. -/
def start_527 : Level := feedIn (canon 527)

checkpoints round527 := roundSchedule from start_527

theorem round_527 : Round 527 :=
  round_of_run rfl round527_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 528 items, with the next item in the line. -/
def start_528 : Level := feedIn (canon 528)

checkpoints round528 := roundSchedule from start_528

theorem round_528 : Round 528 :=
  round_of_run rfl round528_run (by circuit_decide) (by circuit_decide)

theorem rounds_513 (n : ℕ) (h1 : 513 ≤ n) (h2 : n < 529) : Round n := by
  interval_cases n
  exacts [
    round_513, round_514, round_515, round_516, round_517, round_518, round_519, round_520,
    round_521, round_522, round_523, round_524, round_525, round_526, round_527, round_528]

assert_standard_axioms rounds_513

end Redstone.Exhaustive.ItemSorter
