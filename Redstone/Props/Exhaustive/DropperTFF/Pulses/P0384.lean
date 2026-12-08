import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `384 ≤ j < 408` (`pulses_384`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 384 pulses. -/
def start_384 : Level := canon 384

checkpoints pulse384 := schedule from start_384

theorem pulse_384 : Pulse 384 :=
  pulse_of_run pulse384_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 385 pulses. -/
def start_385 : Level := canon 385

checkpoints pulse385 := schedule from start_385

theorem pulse_385 : Pulse 385 :=
  pulse_of_run pulse385_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 386 pulses. -/
def start_386 : Level := canon 386

checkpoints pulse386 := schedule from start_386

theorem pulse_386 : Pulse 386 :=
  pulse_of_run pulse386_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 387 pulses. -/
def start_387 : Level := canon 387

checkpoints pulse387 := schedule from start_387

theorem pulse_387 : Pulse 387 :=
  pulse_of_run pulse387_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 388 pulses. -/
def start_388 : Level := canon 388

checkpoints pulse388 := schedule from start_388

theorem pulse_388 : Pulse 388 :=
  pulse_of_run pulse388_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 389 pulses. -/
def start_389 : Level := canon 389

checkpoints pulse389 := schedule from start_389

theorem pulse_389 : Pulse 389 :=
  pulse_of_run pulse389_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 390 pulses. -/
def start_390 : Level := canon 390

checkpoints pulse390 := schedule from start_390

theorem pulse_390 : Pulse 390 :=
  pulse_of_run pulse390_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 391 pulses. -/
def start_391 : Level := canon 391

checkpoints pulse391 := schedule from start_391

theorem pulse_391 : Pulse 391 :=
  pulse_of_run pulse391_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 392 pulses. -/
def start_392 : Level := canon 392

checkpoints pulse392 := schedule from start_392

theorem pulse_392 : Pulse 392 :=
  pulse_of_run pulse392_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 393 pulses. -/
def start_393 : Level := canon 393

checkpoints pulse393 := schedule from start_393

theorem pulse_393 : Pulse 393 :=
  pulse_of_run pulse393_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 394 pulses. -/
def start_394 : Level := canon 394

checkpoints pulse394 := schedule from start_394

theorem pulse_394 : Pulse 394 :=
  pulse_of_run pulse394_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 395 pulses. -/
def start_395 : Level := canon 395

checkpoints pulse395 := schedule from start_395

theorem pulse_395 : Pulse 395 :=
  pulse_of_run pulse395_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 396 pulses. -/
def start_396 : Level := canon 396

checkpoints pulse396 := schedule from start_396

theorem pulse_396 : Pulse 396 :=
  pulse_of_run pulse396_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 397 pulses. -/
def start_397 : Level := canon 397

checkpoints pulse397 := schedule from start_397

theorem pulse_397 : Pulse 397 :=
  pulse_of_run pulse397_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 398 pulses. -/
def start_398 : Level := canon 398

checkpoints pulse398 := schedule from start_398

theorem pulse_398 : Pulse 398 :=
  pulse_of_run pulse398_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 399 pulses. -/
def start_399 : Level := canon 399

checkpoints pulse399 := schedule from start_399

theorem pulse_399 : Pulse 399 :=
  pulse_of_run pulse399_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 400 pulses. -/
def start_400 : Level := canon 400

checkpoints pulse400 := schedule from start_400

theorem pulse_400 : Pulse 400 :=
  pulse_of_run pulse400_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 401 pulses. -/
def start_401 : Level := canon 401

checkpoints pulse401 := schedule from start_401

theorem pulse_401 : Pulse 401 :=
  pulse_of_run pulse401_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 402 pulses. -/
def start_402 : Level := canon 402

checkpoints pulse402 := schedule from start_402

theorem pulse_402 : Pulse 402 :=
  pulse_of_run pulse402_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 403 pulses. -/
def start_403 : Level := canon 403

checkpoints pulse403 := schedule from start_403

theorem pulse_403 : Pulse 403 :=
  pulse_of_run pulse403_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 404 pulses. -/
def start_404 : Level := canon 404

checkpoints pulse404 := schedule from start_404

theorem pulse_404 : Pulse 404 :=
  pulse_of_run pulse404_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 405 pulses. -/
def start_405 : Level := canon 405

checkpoints pulse405 := schedule from start_405

theorem pulse_405 : Pulse 405 :=
  pulse_of_run pulse405_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 406 pulses. -/
def start_406 : Level := canon 406

checkpoints pulse406 := schedule from start_406

theorem pulse_406 : Pulse 406 :=
  pulse_of_run pulse406_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 407 pulses. -/
def start_407 : Level := canon 407

checkpoints pulse407 := schedule from start_407

theorem pulse_407 : Pulse 407 :=
  pulse_of_run pulse407_run (by circuit_decide) (by circuit_decide)

theorem pulses_384 (j : ℕ) (h1 : 384 ≤ j) (h2 : j < 408) : Pulse j := by
  interval_cases j
  exacts [
    pulse_384, pulse_385, pulse_386, pulse_387, pulse_388, pulse_389, pulse_390, pulse_391,
    pulse_392, pulse_393, pulse_394, pulse_395, pulse_396, pulse_397, pulse_398, pulse_399,
    pulse_400, pulse_401, pulse_402, pulse_403, pulse_404, pulse_405, pulse_406, pulse_407]

assert_standard_axioms pulses_384

end Redstone.Exhaustive.DropperTFF
