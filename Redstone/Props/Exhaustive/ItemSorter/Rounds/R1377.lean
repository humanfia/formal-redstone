import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1377 ≤ n < 1393` (`rounds_1377`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1377 items, with the next item in the line. -/
def start_1377 : Level := feedIn (canon 1377)

checkpoints round1377 := roundSchedule from start_1377

theorem round_1377 : Round 1377 :=
  round_of_run rfl round1377_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1378 items, with the next item in the line. -/
def start_1378 : Level := feedIn (canon 1378)

checkpoints round1378 := roundSchedule from start_1378

theorem round_1378 : Round 1378 :=
  round_of_run rfl round1378_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1379 items, with the next item in the line. -/
def start_1379 : Level := feedIn (canon 1379)

checkpoints round1379 := roundSchedule from start_1379

theorem round_1379 : Round 1379 :=
  round_of_run rfl round1379_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1380 items, with the next item in the line. -/
def start_1380 : Level := feedIn (canon 1380)

checkpoints round1380 := roundSchedule from start_1380

theorem round_1380 : Round 1380 :=
  round_of_run rfl round1380_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1381 items, with the next item in the line. -/
def start_1381 : Level := feedIn (canon 1381)

checkpoints round1381 := roundSchedule from start_1381

theorem round_1381 : Round 1381 :=
  round_of_run rfl round1381_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1382 items, with the next item in the line. -/
def start_1382 : Level := feedIn (canon 1382)

checkpoints round1382 := roundSchedule from start_1382

theorem round_1382 : Round 1382 :=
  round_of_run rfl round1382_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1383 items, with the next item in the line. -/
def start_1383 : Level := feedIn (canon 1383)

checkpoints round1383 := roundSchedule from start_1383

theorem round_1383 : Round 1383 :=
  round_of_run rfl round1383_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1384 items, with the next item in the line. -/
def start_1384 : Level := feedIn (canon 1384)

checkpoints round1384 := roundSchedule from start_1384

theorem round_1384 : Round 1384 :=
  round_of_run rfl round1384_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1385 items, with the next item in the line. -/
def start_1385 : Level := feedIn (canon 1385)

checkpoints round1385 := roundSchedule from start_1385

theorem round_1385 : Round 1385 :=
  round_of_run rfl round1385_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1386 items, with the next item in the line. -/
def start_1386 : Level := feedIn (canon 1386)

checkpoints round1386 := roundSchedule from start_1386

theorem round_1386 : Round 1386 :=
  round_of_run rfl round1386_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1387 items, with the next item in the line. -/
def start_1387 : Level := feedIn (canon 1387)

checkpoints round1387 := roundSchedule from start_1387

theorem round_1387 : Round 1387 :=
  round_of_run rfl round1387_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1388 items, with the next item in the line. -/
def start_1388 : Level := feedIn (canon 1388)

checkpoints round1388 := roundSchedule from start_1388

theorem round_1388 : Round 1388 :=
  round_of_run rfl round1388_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1389 items, with the next item in the line. -/
def start_1389 : Level := feedIn (canon 1389)

checkpoints round1389 := roundSchedule from start_1389

theorem round_1389 : Round 1389 :=
  round_of_run rfl round1389_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1390 items, with the next item in the line. -/
def start_1390 : Level := feedIn (canon 1390)

checkpoints round1390 := roundSchedule from start_1390

theorem round_1390 : Round 1390 :=
  round_of_run rfl round1390_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1391 items, with the next item in the line. -/
def start_1391 : Level := feedIn (canon 1391)

checkpoints round1391 := roundSchedule from start_1391

theorem round_1391 : Round 1391 :=
  round_of_run rfl round1391_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1392 items, with the next item in the line. -/
def start_1392 : Level := feedIn (canon 1392)

checkpoints round1392 := roundSchedule from start_1392

theorem round_1392 : Round 1392 :=
  round_of_run rfl round1392_run (by circuit_decide) (by circuit_decide)

theorem rounds_1377 (n : ℕ) (h1 : 1377 ≤ n) (h2 : n < 1393) : Round n := by
  interval_cases n
  exacts [
    round_1377, round_1378, round_1379, round_1380, round_1381, round_1382, round_1383, round_1384,
    round_1385, round_1386, round_1387, round_1388, round_1389, round_1390, round_1391, round_1392]

assert_standard_axioms rounds_1377

end Redstone.Exhaustive.ItemSorter
