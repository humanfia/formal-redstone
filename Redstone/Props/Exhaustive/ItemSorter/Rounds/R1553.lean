import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1553 ≤ n < 1569` (`rounds_1553`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1553 items, with the next item in the line. -/
def start_1553 : Level := feedIn (canon 1553)

checkpoints round1553 := roundSchedule from start_1553

theorem round_1553 : Round 1553 :=
  round_of_run rfl round1553_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1554 items, with the next item in the line. -/
def start_1554 : Level := feedIn (canon 1554)

checkpoints round1554 := roundSchedule from start_1554

theorem round_1554 : Round 1554 :=
  round_of_run rfl round1554_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1555 items, with the next item in the line. -/
def start_1555 : Level := feedIn (canon 1555)

checkpoints round1555 := roundSchedule from start_1555

theorem round_1555 : Round 1555 :=
  round_of_run rfl round1555_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1556 items, with the next item in the line. -/
def start_1556 : Level := feedIn (canon 1556)

checkpoints round1556 := roundSchedule from start_1556

theorem round_1556 : Round 1556 :=
  round_of_run rfl round1556_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1557 items, with the next item in the line. -/
def start_1557 : Level := feedIn (canon 1557)

checkpoints round1557 := roundSchedule from start_1557

theorem round_1557 : Round 1557 :=
  round_of_run rfl round1557_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1558 items, with the next item in the line. -/
def start_1558 : Level := feedIn (canon 1558)

checkpoints round1558 := roundSchedule from start_1558

theorem round_1558 : Round 1558 :=
  round_of_run rfl round1558_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1559 items, with the next item in the line. -/
def start_1559 : Level := feedIn (canon 1559)

checkpoints round1559 := roundSchedule from start_1559

theorem round_1559 : Round 1559 :=
  round_of_run rfl round1559_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1560 items, with the next item in the line. -/
def start_1560 : Level := feedIn (canon 1560)

checkpoints round1560 := roundSchedule from start_1560

theorem round_1560 : Round 1560 :=
  round_of_run rfl round1560_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1561 items, with the next item in the line. -/
def start_1561 : Level := feedIn (canon 1561)

checkpoints round1561 := roundSchedule from start_1561

theorem round_1561 : Round 1561 :=
  round_of_run rfl round1561_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1562 items, with the next item in the line. -/
def start_1562 : Level := feedIn (canon 1562)

checkpoints round1562 := roundSchedule from start_1562

theorem round_1562 : Round 1562 :=
  round_of_run rfl round1562_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1563 items, with the next item in the line. -/
def start_1563 : Level := feedIn (canon 1563)

checkpoints round1563 := roundSchedule from start_1563

theorem round_1563 : Round 1563 :=
  round_of_run rfl round1563_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1564 items, with the next item in the line. -/
def start_1564 : Level := feedIn (canon 1564)

checkpoints round1564 := roundSchedule from start_1564

theorem round_1564 : Round 1564 :=
  round_of_run rfl round1564_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1565 items, with the next item in the line. -/
def start_1565 : Level := feedIn (canon 1565)

checkpoints round1565 := roundSchedule from start_1565

theorem round_1565 : Round 1565 :=
  round_of_run rfl round1565_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1566 items, with the next item in the line. -/
def start_1566 : Level := feedIn (canon 1566)

checkpoints round1566 := roundSchedule from start_1566

theorem round_1566 : Round 1566 :=
  round_of_run rfl round1566_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1567 items, with the next item in the line. -/
def start_1567 : Level := feedIn (canon 1567)

checkpoints round1567 := roundSchedule from start_1567

theorem round_1567 : Round 1567 :=
  round_of_run rfl round1567_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1568 items, with the next item in the line. -/
def start_1568 : Level := feedIn (canon 1568)

checkpoints round1568 := roundSchedule from start_1568

theorem round_1568 : Round 1568 :=
  round_of_run rfl round1568_run (by circuit_decide) (by circuit_decide)

theorem rounds_1553 (n : ℕ) (h1 : 1553 ≤ n) (h2 : n < 1569) : Round n := by
  interval_cases n
  exacts [
    round_1553, round_1554, round_1555, round_1556, round_1557, round_1558, round_1559, round_1560,
    round_1561, round_1562, round_1563, round_1564, round_1565, round_1566, round_1567, round_1568]

assert_standard_axioms rounds_1553

end Redstone.Exhaustive.ItemSorter
