import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1329 ≤ n < 1345` (`rounds_1329`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1329 items, with the next item in the line. -/
def start_1329 : Level := feedIn (canon 1329)

checkpoints round1329 := roundSchedule from start_1329

theorem round_1329 : Round 1329 :=
  round_of_run rfl round1329_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1330 items, with the next item in the line. -/
def start_1330 : Level := feedIn (canon 1330)

checkpoints round1330 := roundSchedule from start_1330

theorem round_1330 : Round 1330 :=
  round_of_run rfl round1330_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1331 items, with the next item in the line. -/
def start_1331 : Level := feedIn (canon 1331)

checkpoints round1331 := roundSchedule from start_1331

theorem round_1331 : Round 1331 :=
  round_of_run rfl round1331_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1332 items, with the next item in the line. -/
def start_1332 : Level := feedIn (canon 1332)

checkpoints round1332 := roundSchedule from start_1332

theorem round_1332 : Round 1332 :=
  round_of_run rfl round1332_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1333 items, with the next item in the line. -/
def start_1333 : Level := feedIn (canon 1333)

checkpoints round1333 := roundSchedule from start_1333

theorem round_1333 : Round 1333 :=
  round_of_run rfl round1333_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1334 items, with the next item in the line. -/
def start_1334 : Level := feedIn (canon 1334)

checkpoints round1334 := roundSchedule from start_1334

theorem round_1334 : Round 1334 :=
  round_of_run rfl round1334_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1335 items, with the next item in the line. -/
def start_1335 : Level := feedIn (canon 1335)

checkpoints round1335 := roundSchedule from start_1335

theorem round_1335 : Round 1335 :=
  round_of_run rfl round1335_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1336 items, with the next item in the line. -/
def start_1336 : Level := feedIn (canon 1336)

checkpoints round1336 := roundSchedule from start_1336

theorem round_1336 : Round 1336 :=
  round_of_run rfl round1336_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1337 items, with the next item in the line. -/
def start_1337 : Level := feedIn (canon 1337)

checkpoints round1337 := roundSchedule from start_1337

theorem round_1337 : Round 1337 :=
  round_of_run rfl round1337_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1338 items, with the next item in the line. -/
def start_1338 : Level := feedIn (canon 1338)

checkpoints round1338 := roundSchedule from start_1338

theorem round_1338 : Round 1338 :=
  round_of_run rfl round1338_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1339 items, with the next item in the line. -/
def start_1339 : Level := feedIn (canon 1339)

checkpoints round1339 := roundSchedule from start_1339

theorem round_1339 : Round 1339 :=
  round_of_run rfl round1339_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1340 items, with the next item in the line. -/
def start_1340 : Level := feedIn (canon 1340)

checkpoints round1340 := roundSchedule from start_1340

theorem round_1340 : Round 1340 :=
  round_of_run rfl round1340_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1341 items, with the next item in the line. -/
def start_1341 : Level := feedIn (canon 1341)

checkpoints round1341 := roundSchedule from start_1341

theorem round_1341 : Round 1341 :=
  round_of_run rfl round1341_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1342 items, with the next item in the line. -/
def start_1342 : Level := feedIn (canon 1342)

checkpoints round1342 := roundSchedule from start_1342

theorem round_1342 : Round 1342 :=
  round_of_run rfl round1342_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1343 items, with the next item in the line. -/
def start_1343 : Level := feedIn (canon 1343)

checkpoints round1343 := roundSchedule from start_1343

theorem round_1343 : Round 1343 :=
  round_of_run rfl round1343_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1344 items, with the next item in the line. -/
def start_1344 : Level := feedIn (canon 1344)

checkpoints round1344 := roundSchedule from start_1344

theorem round_1344 : Round 1344 :=
  round_of_run rfl round1344_run (by circuit_decide) (by circuit_decide)

theorem rounds_1329 (n : ℕ) (h1 : 1329 ≤ n) (h2 : n < 1345) : Round n := by
  interval_cases n
  exacts [
    round_1329, round_1330, round_1331, round_1332, round_1333, round_1334, round_1335, round_1336,
    round_1337, round_1338, round_1339, round_1340, round_1341, round_1342, round_1343, round_1344]

assert_standard_axioms rounds_1329

end Redstone.Exhaustive.ItemSorter
