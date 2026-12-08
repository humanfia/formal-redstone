import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1361 ≤ n < 1377` (`rounds_1361`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1361 items, with the next item in the line. -/
def start_1361 : Level := feedIn (canon 1361)

checkpoints round1361 := roundSchedule from start_1361

theorem round_1361 : Round 1361 :=
  round_of_run rfl round1361_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1362 items, with the next item in the line. -/
def start_1362 : Level := feedIn (canon 1362)

checkpoints round1362 := roundSchedule from start_1362

theorem round_1362 : Round 1362 :=
  round_of_run rfl round1362_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1363 items, with the next item in the line. -/
def start_1363 : Level := feedIn (canon 1363)

checkpoints round1363 := roundSchedule from start_1363

theorem round_1363 : Round 1363 :=
  round_of_run rfl round1363_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1364 items, with the next item in the line. -/
def start_1364 : Level := feedIn (canon 1364)

checkpoints round1364 := roundSchedule from start_1364

theorem round_1364 : Round 1364 :=
  round_of_run rfl round1364_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1365 items, with the next item in the line. -/
def start_1365 : Level := feedIn (canon 1365)

checkpoints round1365 := roundSchedule from start_1365

theorem round_1365 : Round 1365 :=
  round_of_run rfl round1365_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1366 items, with the next item in the line. -/
def start_1366 : Level := feedIn (canon 1366)

checkpoints round1366 := roundSchedule from start_1366

theorem round_1366 : Round 1366 :=
  round_of_run rfl round1366_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1367 items, with the next item in the line. -/
def start_1367 : Level := feedIn (canon 1367)

checkpoints round1367 := roundSchedule from start_1367

theorem round_1367 : Round 1367 :=
  round_of_run rfl round1367_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1368 items, with the next item in the line. -/
def start_1368 : Level := feedIn (canon 1368)

checkpoints round1368 := roundSchedule from start_1368

theorem round_1368 : Round 1368 :=
  round_of_run rfl round1368_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1369 items, with the next item in the line. -/
def start_1369 : Level := feedIn (canon 1369)

checkpoints round1369 := roundSchedule from start_1369

theorem round_1369 : Round 1369 :=
  round_of_run rfl round1369_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1370 items, with the next item in the line. -/
def start_1370 : Level := feedIn (canon 1370)

checkpoints round1370 := roundSchedule from start_1370

theorem round_1370 : Round 1370 :=
  round_of_run rfl round1370_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1371 items, with the next item in the line. -/
def start_1371 : Level := feedIn (canon 1371)

checkpoints round1371 := roundSchedule from start_1371

theorem round_1371 : Round 1371 :=
  round_of_run rfl round1371_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1372 items, with the next item in the line. -/
def start_1372 : Level := feedIn (canon 1372)

checkpoints round1372 := roundSchedule from start_1372

theorem round_1372 : Round 1372 :=
  round_of_run rfl round1372_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1373 items, with the next item in the line. -/
def start_1373 : Level := feedIn (canon 1373)

checkpoints round1373 := roundSchedule from start_1373

theorem round_1373 : Round 1373 :=
  round_of_run rfl round1373_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1374 items, with the next item in the line. -/
def start_1374 : Level := feedIn (canon 1374)

checkpoints round1374 := roundSchedule from start_1374

theorem round_1374 : Round 1374 :=
  round_of_run rfl round1374_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1375 items, with the next item in the line. -/
def start_1375 : Level := feedIn (canon 1375)

checkpoints round1375 := roundSchedule from start_1375

theorem round_1375 : Round 1375 :=
  round_of_run rfl round1375_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1376 items, with the next item in the line. -/
def start_1376 : Level := feedIn (canon 1376)

checkpoints round1376 := roundSchedule from start_1376

theorem round_1376 : Round 1376 :=
  round_of_run rfl round1376_run (by circuit_decide) (by circuit_decide)

theorem rounds_1361 (n : ℕ) (h1 : 1361 ≤ n) (h2 : n < 1377) : Round n := by
  interval_cases n
  exacts [
    round_1361, round_1362, round_1363, round_1364, round_1365, round_1366, round_1367, round_1368,
    round_1369, round_1370, round_1371, round_1372, round_1373, round_1374, round_1375, round_1376]

assert_standard_axioms rounds_1361

end Redstone.Exhaustive.ItemSorter
