import Runner.Json
import Runner.Snbt
import Runner.Trace
import Runner.Compare
import Runner.SelfCheck

/-!
# The runner

Runs the scenarios recorded from a real Minecraft 26.3 server through the Lean model of
`formal/Redstone` and compares the two, game tick by game tick (`conformance/data/FORMAT.md`):

* `Runner.Json`, `Runner.Snbt`: the values that scenarios and traces are made of;
* `Runner.Trace`: scenarios, the frames of a trace, and where the trace of a scenario is;
* `Runner.Compare`: the run of a scenario, and the differences from the server (`Divergence`);
* `Runner.SelfCheck`: the container signal of the model against `Float32`.

The executable `runner` (`Main.lean`) is what `conformance/driver/driver.py` calls.
-/
