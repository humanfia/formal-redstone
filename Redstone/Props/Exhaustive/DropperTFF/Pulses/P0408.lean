import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `408 ≤ j < 432` (`pulses_408`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 408 pulses. -/
def start_408 : Level := canon 408

checkpoints pulse408 := schedule from start_408

theorem pulse_408 : Pulse 408 :=
  pulse_of_run pulse408_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 409 pulses. -/
def start_409 : Level := canon 409

checkpoints pulse409 := schedule from start_409

theorem pulse_409 : Pulse 409 :=
  pulse_of_run pulse409_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 410 pulses. -/
def start_410 : Level := canon 410

checkpoints pulse410 := schedule from start_410

theorem pulse_410 : Pulse 410 :=
  pulse_of_run pulse410_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 411 pulses. -/
def start_411 : Level := canon 411

checkpoints pulse411 := schedule from start_411

theorem pulse_411 : Pulse 411 :=
  pulse_of_run pulse411_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 412 pulses. -/
def start_412 : Level := canon 412

checkpoints pulse412 := schedule from start_412

theorem pulse_412 : Pulse 412 :=
  pulse_of_run pulse412_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 413 pulses. -/
def start_413 : Level := canon 413

checkpoints pulse413 := schedule from start_413

theorem pulse_413 : Pulse 413 :=
  pulse_of_run pulse413_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 414 pulses. -/
def start_414 : Level := canon 414

checkpoints pulse414 := schedule from start_414

theorem pulse_414 : Pulse 414 :=
  pulse_of_run pulse414_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 415 pulses. -/
def start_415 : Level := canon 415

checkpoints pulse415 := schedule from start_415

theorem pulse_415 : Pulse 415 :=
  pulse_of_run pulse415_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 416 pulses. -/
def start_416 : Level := canon 416

checkpoints pulse416 := schedule from start_416

theorem pulse_416 : Pulse 416 :=
  pulse_of_run pulse416_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 417 pulses. -/
def start_417 : Level := canon 417

checkpoints pulse417 := schedule from start_417

theorem pulse_417 : Pulse 417 :=
  pulse_of_run pulse417_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 418 pulses. -/
def start_418 : Level := canon 418

checkpoints pulse418 := schedule from start_418

theorem pulse_418 : Pulse 418 :=
  pulse_of_run pulse418_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 419 pulses. -/
def start_419 : Level := canon 419

checkpoints pulse419 := schedule from start_419

theorem pulse_419 : Pulse 419 :=
  pulse_of_run pulse419_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 420 pulses. -/
def start_420 : Level := canon 420

checkpoints pulse420 := schedule from start_420

theorem pulse_420 : Pulse 420 :=
  pulse_of_run pulse420_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 421 pulses. -/
def start_421 : Level := canon 421

checkpoints pulse421 := schedule from start_421

theorem pulse_421 : Pulse 421 :=
  pulse_of_run pulse421_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 422 pulses. -/
def start_422 : Level := canon 422

checkpoints pulse422 := schedule from start_422

theorem pulse_422 : Pulse 422 :=
  pulse_of_run pulse422_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 423 pulses. -/
def start_423 : Level := canon 423

checkpoints pulse423 := schedule from start_423

theorem pulse_423 : Pulse 423 :=
  pulse_of_run pulse423_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 424 pulses. -/
def start_424 : Level := canon 424

checkpoints pulse424 := schedule from start_424

theorem pulse_424 : Pulse 424 :=
  pulse_of_run pulse424_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 425 pulses. -/
def start_425 : Level := canon 425

checkpoints pulse425 := schedule from start_425

theorem pulse_425 : Pulse 425 :=
  pulse_of_run pulse425_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 426 pulses. -/
def start_426 : Level := canon 426

checkpoints pulse426 := schedule from start_426

theorem pulse_426 : Pulse 426 :=
  pulse_of_run pulse426_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 427 pulses. -/
def start_427 : Level := canon 427

checkpoints pulse427 := schedule from start_427

theorem pulse_427 : Pulse 427 :=
  pulse_of_run pulse427_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 428 pulses. -/
def start_428 : Level := canon 428

checkpoints pulse428 := schedule from start_428

theorem pulse_428 : Pulse 428 :=
  pulse_of_run pulse428_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 429 pulses. -/
def start_429 : Level := canon 429

checkpoints pulse429 := schedule from start_429

theorem pulse_429 : Pulse 429 :=
  pulse_of_run pulse429_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 430 pulses. -/
def start_430 : Level := canon 430

checkpoints pulse430 := schedule from start_430

theorem pulse_430 : Pulse 430 :=
  pulse_of_run pulse430_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 431 pulses. -/
def start_431 : Level := canon 431

checkpoints pulse431 := schedule from start_431

theorem pulse_431 : Pulse 431 :=
  pulse_of_run pulse431_run (by circuit_decide) (by circuit_decide)

theorem pulses_408 (j : ℕ) (h1 : 408 ≤ j) (h2 : j < 432) : Pulse j := by
  interval_cases j
  exacts [
    pulse_408, pulse_409, pulse_410, pulse_411, pulse_412, pulse_413, pulse_414, pulse_415,
    pulse_416, pulse_417, pulse_418, pulse_419, pulse_420, pulse_421, pulse_422, pulse_423,
    pulse_424, pulse_425, pulse_426, pulse_427, pulse_428, pulse_429, pulse_430, pulse_431]

assert_standard_axioms pulses_408

end Redstone.Exhaustive.DropperTFF
