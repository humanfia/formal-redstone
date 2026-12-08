import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1409 ≤ n < 1425` (`rounds_1409`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1409 items, with the next item in the line. -/
def start_1409 : Level := feedIn (canon 1409)

checkpoints round1409 := roundSchedule from start_1409

theorem round_1409 : Round 1409 :=
  round_of_run rfl round1409_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1410 items, with the next item in the line. -/
def start_1410 : Level := feedIn (canon 1410)

checkpoints round1410 := roundSchedule from start_1410

theorem round_1410 : Round 1410 :=
  round_of_run rfl round1410_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1411 items, with the next item in the line. -/
def start_1411 : Level := feedIn (canon 1411)

checkpoints round1411 := roundSchedule from start_1411

theorem round_1411 : Round 1411 :=
  round_of_run rfl round1411_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1412 items, with the next item in the line. -/
def start_1412 : Level := feedIn (canon 1412)

checkpoints round1412 := roundSchedule from start_1412

theorem round_1412 : Round 1412 :=
  round_of_run rfl round1412_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1413 items, with the next item in the line. -/
def start_1413 : Level := feedIn (canon 1413)

checkpoints round1413 := roundSchedule from start_1413

theorem round_1413 : Round 1413 :=
  round_of_run rfl round1413_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1414 items, with the next item in the line. -/
def start_1414 : Level := feedIn (canon 1414)

checkpoints round1414 := roundSchedule from start_1414

theorem round_1414 : Round 1414 :=
  round_of_run rfl round1414_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1415 items, with the next item in the line. -/
def start_1415 : Level := feedIn (canon 1415)

checkpoints round1415 := roundSchedule from start_1415

theorem round_1415 : Round 1415 :=
  round_of_run rfl round1415_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1416 items, with the next item in the line. -/
def start_1416 : Level := feedIn (canon 1416)

checkpoints round1416 := roundSchedule from start_1416

theorem round_1416 : Round 1416 :=
  round_of_run rfl round1416_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1417 items, with the next item in the line. -/
def start_1417 : Level := feedIn (canon 1417)

checkpoints round1417 := roundSchedule from start_1417

theorem round_1417 : Round 1417 :=
  round_of_run rfl round1417_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1418 items, with the next item in the line. -/
def start_1418 : Level := feedIn (canon 1418)

checkpoints round1418 := roundSchedule from start_1418

theorem round_1418 : Round 1418 :=
  round_of_run rfl round1418_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1419 items, with the next item in the line. -/
def start_1419 : Level := feedIn (canon 1419)

checkpoints round1419 := roundSchedule from start_1419

theorem round_1419 : Round 1419 :=
  round_of_run rfl round1419_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1420 items, with the next item in the line. -/
def start_1420 : Level := feedIn (canon 1420)

checkpoints round1420 := roundSchedule from start_1420

theorem round_1420 : Round 1420 :=
  round_of_run rfl round1420_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1421 items, with the next item in the line. -/
def start_1421 : Level := feedIn (canon 1421)

checkpoints round1421 := roundSchedule from start_1421

theorem round_1421 : Round 1421 :=
  round_of_run rfl round1421_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1422 items, with the next item in the line. -/
def start_1422 : Level := feedIn (canon 1422)

checkpoints round1422 := roundSchedule from start_1422

theorem round_1422 : Round 1422 :=
  round_of_run rfl round1422_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1423 items, with the next item in the line. -/
def start_1423 : Level := feedIn (canon 1423)

checkpoints round1423 := roundSchedule from start_1423

theorem round_1423 : Round 1423 :=
  round_of_run rfl round1423_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1424 items, with the next item in the line. -/
def start_1424 : Level := feedIn (canon 1424)

checkpoints round1424 := roundSchedule from start_1424

theorem round_1424 : Round 1424 :=
  round_of_run rfl round1424_run (by circuit_decide) (by circuit_decide)

theorem rounds_1409 (n : ℕ) (h1 : 1409 ≤ n) (h2 : n < 1425) : Round n := by
  interval_cases n
  exacts [
    round_1409, round_1410, round_1411, round_1412, round_1413, round_1414, round_1415, round_1416,
    round_1417, round_1418, round_1419, round_1420, round_1421, round_1422, round_1423, round_1424]

assert_standard_axioms rounds_1409

end Redstone.Exhaustive.ItemSorter
