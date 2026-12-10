import Runner.Json
import Runner.Trace
import Runner.Compare
import Runner.Nbt

/-!
# The runner

Runs the scenarios recorded from a real Minecraft 26.3 server through the Lean model,
`RedstoneCore` (`formal/`), and compares the two, game tick by game tick (`conformance/data/FORMAT.md`):

* `Runner.Json`, `Runner.Nbt`: the values that scenarios and traces are made of;
* `Runner.Trace`: scenarios, the frames of a trace, and where the trace of a scenario is;
* `Runner.Compare`: the run of a scenario, and the differences from the server (`Divergence`).

The executable `runner` (`Main.lean`) is what `conformance/driver/driver.py` calls.
-/
