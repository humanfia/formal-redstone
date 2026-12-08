import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `497 ≤ n < 513` (`rounds_497`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 497 items, with the next item in the line. -/
def start_497 : Level := feedIn (canon 497)

checkpoints round497 := roundSchedule from start_497

theorem round_497 : Round 497 :=
  round_of_run rfl round497_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 498 items, with the next item in the line. -/
def start_498 : Level := feedIn (canon 498)

checkpoints round498 := roundSchedule from start_498

theorem round_498 : Round 498 :=
  round_of_run rfl round498_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 499 items, with the next item in the line. -/
def start_499 : Level := feedIn (canon 499)

checkpoints round499 := roundSchedule from start_499

theorem round_499 : Round 499 :=
  round_of_run rfl round499_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 500 items, with the next item in the line. -/
def start_500 : Level := feedIn (canon 500)

checkpoints round500 := roundSchedule from start_500

theorem round_500 : Round 500 :=
  round_of_run rfl round500_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 501 items, with the next item in the line. -/
def start_501 : Level := feedIn (canon 501)

checkpoints round501 := roundSchedule from start_501

theorem round_501 : Round 501 :=
  round_of_run rfl round501_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 502 items, with the next item in the line. -/
def start_502 : Level := feedIn (canon 502)

checkpoints round502 := roundSchedule from start_502

theorem round_502 : Round 502 :=
  round_of_run rfl round502_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 503 items, with the next item in the line. -/
def start_503 : Level := feedIn (canon 503)

checkpoints round503 := roundSchedule from start_503

theorem round_503 : Round 503 :=
  round_of_run rfl round503_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 504 items, with the next item in the line. -/
def start_504 : Level := feedIn (canon 504)

checkpoints round504 := roundSchedule from start_504

theorem round_504 : Round 504 :=
  round_of_run rfl round504_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 505 items, with the next item in the line. -/
def start_505 : Level := feedIn (canon 505)

checkpoints round505 := roundSchedule from start_505

theorem round_505 : Round 505 :=
  round_of_run rfl round505_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 506 items, with the next item in the line. -/
def start_506 : Level := feedIn (canon 506)

checkpoints round506 := roundSchedule from start_506

theorem round_506 : Round 506 :=
  round_of_run rfl round506_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 507 items, with the next item in the line. -/
def start_507 : Level := feedIn (canon 507)

checkpoints round507 := roundSchedule from start_507

theorem round_507 : Round 507 :=
  round_of_run rfl round507_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 508 items, with the next item in the line. -/
def start_508 : Level := feedIn (canon 508)

checkpoints round508 := roundSchedule from start_508

theorem round_508 : Round 508 :=
  round_of_run rfl round508_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 509 items, with the next item in the line. -/
def start_509 : Level := feedIn (canon 509)

checkpoints round509 := roundSchedule from start_509

theorem round_509 : Round 509 :=
  round_of_run rfl round509_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 510 items, with the next item in the line. -/
def start_510 : Level := feedIn (canon 510)

checkpoints round510 := roundSchedule from start_510

theorem round_510 : Round 510 :=
  round_of_run rfl round510_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 511 items, with the next item in the line. -/
def start_511 : Level := feedIn (canon 511)

checkpoints round511 := roundSchedule from start_511

theorem round_511 : Round 511 :=
  round_of_run rfl round511_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 512 items, with the next item in the line. -/
def start_512 : Level := feedIn (canon 512)

checkpoints round512 := roundSchedule from start_512

theorem round_512 : Round 512 :=
  round_of_run rfl round512_run (by circuit_decide) (by circuit_decide)

theorem rounds_497 (n : ℕ) (h1 : 497 ≤ n) (h2 : n < 513) : Round n := by
  interval_cases n
  exacts [
    round_497, round_498, round_499, round_500, round_501, round_502, round_503, round_504,
    round_505, round_506, round_507, round_508, round_509, round_510, round_511, round_512]

assert_standard_axioms rounds_497

end Redstone.Exhaustive.ItemSorter
