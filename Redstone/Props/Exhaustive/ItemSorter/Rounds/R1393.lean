import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1393 ≤ n < 1409` (`rounds_1393`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1393 items, with the next item in the line. -/
def start_1393 : Level := feedIn (canon 1393)

checkpoints round1393 := roundSchedule from start_1393

theorem round_1393 : Round 1393 :=
  round_of_run rfl round1393_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1394 items, with the next item in the line. -/
def start_1394 : Level := feedIn (canon 1394)

checkpoints round1394 := roundSchedule from start_1394

theorem round_1394 : Round 1394 :=
  round_of_run rfl round1394_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1395 items, with the next item in the line. -/
def start_1395 : Level := feedIn (canon 1395)

checkpoints round1395 := roundSchedule from start_1395

theorem round_1395 : Round 1395 :=
  round_of_run rfl round1395_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1396 items, with the next item in the line. -/
def start_1396 : Level := feedIn (canon 1396)

checkpoints round1396 := roundSchedule from start_1396

theorem round_1396 : Round 1396 :=
  round_of_run rfl round1396_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1397 items, with the next item in the line. -/
def start_1397 : Level := feedIn (canon 1397)

checkpoints round1397 := roundSchedule from start_1397

theorem round_1397 : Round 1397 :=
  round_of_run rfl round1397_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1398 items, with the next item in the line. -/
def start_1398 : Level := feedIn (canon 1398)

checkpoints round1398 := roundSchedule from start_1398

theorem round_1398 : Round 1398 :=
  round_of_run rfl round1398_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1399 items, with the next item in the line. -/
def start_1399 : Level := feedIn (canon 1399)

checkpoints round1399 := roundSchedule from start_1399

theorem round_1399 : Round 1399 :=
  round_of_run rfl round1399_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1400 items, with the next item in the line. -/
def start_1400 : Level := feedIn (canon 1400)

checkpoints round1400 := roundSchedule from start_1400

theorem round_1400 : Round 1400 :=
  round_of_run rfl round1400_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1401 items, with the next item in the line. -/
def start_1401 : Level := feedIn (canon 1401)

checkpoints round1401 := roundSchedule from start_1401

theorem round_1401 : Round 1401 :=
  round_of_run rfl round1401_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1402 items, with the next item in the line. -/
def start_1402 : Level := feedIn (canon 1402)

checkpoints round1402 := roundSchedule from start_1402

theorem round_1402 : Round 1402 :=
  round_of_run rfl round1402_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1403 items, with the next item in the line. -/
def start_1403 : Level := feedIn (canon 1403)

checkpoints round1403 := roundSchedule from start_1403

theorem round_1403 : Round 1403 :=
  round_of_run rfl round1403_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1404 items, with the next item in the line. -/
def start_1404 : Level := feedIn (canon 1404)

checkpoints round1404 := roundSchedule from start_1404

theorem round_1404 : Round 1404 :=
  round_of_run rfl round1404_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1405 items, with the next item in the line. -/
def start_1405 : Level := feedIn (canon 1405)

checkpoints round1405 := roundSchedule from start_1405

theorem round_1405 : Round 1405 :=
  round_of_run rfl round1405_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1406 items, with the next item in the line. -/
def start_1406 : Level := feedIn (canon 1406)

checkpoints round1406 := roundSchedule from start_1406

theorem round_1406 : Round 1406 :=
  round_of_run rfl round1406_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1407 items, with the next item in the line. -/
def start_1407 : Level := feedIn (canon 1407)

checkpoints round1407 := roundSchedule from start_1407

theorem round_1407 : Round 1407 :=
  round_of_run rfl round1407_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1408 items, with the next item in the line. -/
def start_1408 : Level := feedIn (canon 1408)

checkpoints round1408 := roundSchedule from start_1408

theorem round_1408 : Round 1408 :=
  round_of_run rfl round1408_run (by circuit_decide) (by circuit_decide)

theorem rounds_1393 (n : ℕ) (h1 : 1393 ≤ n) (h2 : n < 1409) : Round n := by
  interval_cases n
  exacts [
    round_1393, round_1394, round_1395, round_1396, round_1397, round_1398, round_1399, round_1400,
    round_1401, round_1402, round_1403, round_1404, round_1405, round_1406, round_1407, round_1408]

assert_standard_axioms rounds_1393

end Redstone.Exhaustive.ItemSorter
