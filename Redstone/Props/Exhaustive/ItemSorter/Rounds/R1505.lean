import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1505 ≤ n < 1521` (`rounds_1505`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1505 items, with the next item in the line. -/
def start_1505 : Level := feedIn (canon 1505)

checkpoints round1505 := roundSchedule from start_1505

theorem round_1505 : Round 1505 :=
  round_of_run rfl round1505_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1506 items, with the next item in the line. -/
def start_1506 : Level := feedIn (canon 1506)

checkpoints round1506 := roundSchedule from start_1506

theorem round_1506 : Round 1506 :=
  round_of_run rfl round1506_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1507 items, with the next item in the line. -/
def start_1507 : Level := feedIn (canon 1507)

checkpoints round1507 := roundSchedule from start_1507

theorem round_1507 : Round 1507 :=
  round_of_run rfl round1507_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1508 items, with the next item in the line. -/
def start_1508 : Level := feedIn (canon 1508)

checkpoints round1508 := roundSchedule from start_1508

theorem round_1508 : Round 1508 :=
  round_of_run rfl round1508_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1509 items, with the next item in the line. -/
def start_1509 : Level := feedIn (canon 1509)

checkpoints round1509 := roundSchedule from start_1509

theorem round_1509 : Round 1509 :=
  round_of_run rfl round1509_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1510 items, with the next item in the line. -/
def start_1510 : Level := feedIn (canon 1510)

checkpoints round1510 := roundSchedule from start_1510

theorem round_1510 : Round 1510 :=
  round_of_run rfl round1510_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1511 items, with the next item in the line. -/
def start_1511 : Level := feedIn (canon 1511)

checkpoints round1511 := roundSchedule from start_1511

theorem round_1511 : Round 1511 :=
  round_of_run rfl round1511_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1512 items, with the next item in the line. -/
def start_1512 : Level := feedIn (canon 1512)

checkpoints round1512 := roundSchedule from start_1512

theorem round_1512 : Round 1512 :=
  round_of_run rfl round1512_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1513 items, with the next item in the line. -/
def start_1513 : Level := feedIn (canon 1513)

checkpoints round1513 := roundSchedule from start_1513

theorem round_1513 : Round 1513 :=
  round_of_run rfl round1513_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1514 items, with the next item in the line. -/
def start_1514 : Level := feedIn (canon 1514)

checkpoints round1514 := roundSchedule from start_1514

theorem round_1514 : Round 1514 :=
  round_of_run rfl round1514_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1515 items, with the next item in the line. -/
def start_1515 : Level := feedIn (canon 1515)

checkpoints round1515 := roundSchedule from start_1515

theorem round_1515 : Round 1515 :=
  round_of_run rfl round1515_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1516 items, with the next item in the line. -/
def start_1516 : Level := feedIn (canon 1516)

checkpoints round1516 := roundSchedule from start_1516

theorem round_1516 : Round 1516 :=
  round_of_run rfl round1516_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1517 items, with the next item in the line. -/
def start_1517 : Level := feedIn (canon 1517)

checkpoints round1517 := roundSchedule from start_1517

theorem round_1517 : Round 1517 :=
  round_of_run rfl round1517_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1518 items, with the next item in the line. -/
def start_1518 : Level := feedIn (canon 1518)

checkpoints round1518 := roundSchedule from start_1518

theorem round_1518 : Round 1518 :=
  round_of_run rfl round1518_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1519 items, with the next item in the line. -/
def start_1519 : Level := feedIn (canon 1519)

checkpoints round1519 := roundSchedule from start_1519

theorem round_1519 : Round 1519 :=
  round_of_run rfl round1519_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1520 items, with the next item in the line. -/
def start_1520 : Level := feedIn (canon 1520)

checkpoints round1520 := roundSchedule from start_1520

theorem round_1520 : Round 1520 :=
  round_of_run rfl round1520_run (by circuit_decide) (by circuit_decide)

theorem rounds_1505 (n : ℕ) (h1 : 1505 ≤ n) (h2 : n < 1521) : Round n := by
  interval_cases n
  exacts [
    round_1505, round_1506, round_1507, round_1508, round_1509, round_1510, round_1511, round_1512,
    round_1513, round_1514, round_1515, round_1516, round_1517, round_1518, round_1519, round_1520]

assert_standard_axioms rounds_1505

end Redstone.Exhaustive.ItemSorter
