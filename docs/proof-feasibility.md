# Proving circuits by kernel evaluation: what was measured

Theorems about concrete circuits are proved by letting the Lean kernel run the model:
`decide +kernel` on a decidable statement about `Level.step` applied to a concrete level. This
adds no axiom (`#print axioms` shows `propext`, `Classical.choice`, `Quot.sound` at most), and it
only works if the kernel can evaluate the model in reasonable time and memory.

This file records the spike that was run before any proof was written: what was measured, what
did not work, what was changed, and the recipe that follows from it.

**It is a record, not the current state.** The sections are kept as they were written, with
the numbers of their time (a scenario count such as "9826 of 9826" is the count of `lake test`
on the day of that change, not today's). Where the spike left something open that has been
done since, a note says so. The method as it is used today is
[Redstone/Props/Proof/README.md](../Redstone/Proof/README.md); what every proof file costs today is
[theorem-build-times.md](theorem-build-times.md). In short, since the spike:

* the per-tick method is committed and joined: `Level.beqBlocks` with its soundness lemma
  `Level.eq_of_beqBlocks`, the command `checkpoints` that writes the literals and proves the
  per-tick lemmas, and the lemmas that join them into statements about a run
  (`Rules.steps_of_runs` and the `runSchedule_*` lemmas) are in `Redstone/Props/Proof`, and over
  three hundred proof files use them;
* the container signal of a chest or hopper minecart (`Minecart.containerSignal`) uses the
  exact `Container.redstoneSignal`, like the blocks;
* levels with entities are still out of reach: entity motion is `Float`.

## Summary

* On the model as it was (`origin/main` at `7e155d75`), one game tick of a lever and a lamp is
  proved in 0.2 s. Longer runs were not usable: a 15-dust line toggled twice (8 ticks) took
  468 s and 20.7 GB, and did not finish at 16 ticks (killed at 32 GB); a 4-repeater clock failed
  at 8 ticks. Unrelated blocks in the world made it worse (not flat). Anything that removes a
  block was stuck, because `Block.fluidBlock` parsed a string.
* **Decision: the representation behind `World` and `Level.blockEntities` was replaced** by a
  canonical trie on a `Nat` key (`Redstone.Basic.PosMap`), and `Block.fluidBlock` and
  `clearWaterlogged` were made string-free. `lake test` is unchanged: 9826 of 9826 scenarios.
* With that, the cost of a run no longer depends on what else is in the world, and one long
  evaluation grows linearly in time. It still grows linearly in memory, because the kernel
  never frees its cache within one declaration (19.6 GB at 16 ticks of the dust line), and the
  clock still fails at 8 ticks when evaluated in one go.
* **The method that works is one lemma per game tick between state literals.** Each lemma is
  checked in bounded time and memory, whatever came before: 0.06 to 1.1 s per tick for the
  12-block sticky piston, the hopper pair and the repeater clock, at 1.5 GB. On this evidence
  the contingency of the plan (an abstract circuit semantics with simulation proofs) is not
  needed **for circuits without entities**.
* **What the measurements do not cover** (see "What this does not show"): the per-tick lemmas
  were checked one by one and never joined into a theorem about a run; the comparison they use
  is not in the repository; and a level with an entity in it (an item, a minecart, primed TNT, a
  projectile) can be neither evaluated nor checkpointed, because entities are computed in
  `Float`. For those the question the contingency answers is still open.
* Two things a prover must know: check the lemmas of a file **one at a time**
  (`set_option Elab.async false`), and expect **redstone dust** to be the expensive block:
  switching a 15-dust line off was 30 to 60 s and 8.9 GB for that one tick. It was profiled
  afterwards and is now 13 s and 5.1 GB; see "Redstone dust: where the kernel time went".

## How it was measured

Scratch Lean files, one per probe, each run on a compute node of the cluster
(`srun -p cpu -c 8 --mem 32G`) with `lean` directly. The nodes have no `/usr/bin/time`, so:

* **kernel time** is the profiler's cumulative `type checking` time of the file
  (`set_option profiler true`): the time the kernel spent, which for these files is the
  evaluation. It includes about 0.1 to 0.6 s for checking the definitions of the probe itself.
* **peak RSS** is `VmHWM` of the `lean` process, sampled every 0.2 s.
* Wall time is not reported: loading the `.olean` files from the cluster's file system took
  between 3 and 116 s for the same file, depending on the node's cache.

Kernel times of probes that ran while other probes ran on the same node are inflated; where a
number was measured again on a quiet node, the quiet number is given.

Every probe that passed was checked with `#print axioms`: none depends on anything but the three
standard axioms.

The circuits:

* **lever-lamp** (S1): stone, a lever on it, a lamp next to the lever; the lever is used, one
  tick runs, the lamp is lit.
* **clock**: a ring of four repeaters (delay 1) with redstone dust at the corners on a 3×3
  stone floor, started by a block of redstone that is placed for one tick. Period 8.
* **line**: a lever and 15 redstone dust in a row on stone; the lever is used before every
  fourth tick, so the line goes on at tick 1, off at tick 5, and so on.
* **idle**: the empty level.
* **piston**: a sticky piston pushing a row of 12 stone blocks (the limit), powered through a
  lever on a block behind it. The extension takes three ticks.
* **hoppers**: a hopper above a hopper, with 1 or 5 pieces of redstone in the upper one. An item
  moves every 8 ticks.
* **lever pop**: the block under a lever is destroyed; the lever breaks.

"Monolithic" means one `decide +kernel` over the whole run from the initial level, observing
the blocks of the circuit, `overflow`, the number of scheduled ticks and the game time.

## S0: primitives

Each is one `decide +kernel`. Times are from the model after the changes; on the model before
the changes all of them passed too, except `fluidBlock`.

| Probe | Kernel time | Result |
|---|---|---|
| string literal `=`, `≠`, `==` (three theorems) | 33 ms | ok |
| block entity type by `typeName` (`BlockEntity.new? .hopper`) | 15 ms | ok |
| `itemMaxStackSize "minecraft:redstone" = 64` | 400 ms | ok, but slow: a scan of about 320 item names |
| `Block` inequality, `Pos.step`, `attrs.conductor` (three theorems) | 28 ms | ok |
| `Block.fluidBlock (.plain .stone) = .AIR` | **stuck** before, 12 ms after | fixed |
| `ℚ`: `¬ (0 + 1/2 ≥ 1)`, `1/2 + 1/2 ≥ 1` | 3 ms | ok |
| `AnalogSource.roundFloat (1/3)` | 4 ms | ok |
| `Container.roundFloat (1/3)` (uses `Int.log`) | 6 ms | ok |
| `(rules.env maxDepth).block lever` signal | 3 ms | ok |

## S1 to S4: the model before the changes

| Probe | Ticks | Kernel time | Peak RSS | Result |
|---|---|---|---|---|
| S1 lever-lamp | 1 | 0.20 s | 1.1 GB | ok |
| S2 idle | 1 / 4 / 16 / 64 | 4 / 6 / 12 / 44 ms | 1.1 GB | ok, linear |
| S2 clock | 1 | 0.84 s | 1.3 GB | ok |
| S2 clock | 2 | 15.1 s (busy node) | 1.7 GB | ok |
| S2 clock | 4 | 6.8 s (busy node) | 2.1 GB | ok |
| S2 clock | 8 | 681 s | 26.2 GB | **fails**: `(kernel) deterministic timeout` |
| S2 clock | 16, 32, 64 | | | not run |
| S2 line | 1 / 2 / 4 | 13.1 / 12.2 / 12.3 s | 3.9 GB | ok (one switch-on) |
| S2 line | 8 | 468 s | 20.7 GB | ok (switch-on and switch-off) |
| S2 line | 16 | about 15 min | over 32 GB | **killed** by the memory limit of the job |
| S2 line | 32, 64 | | | not run |
| S3 line, 8 ticks, 0 unrelated stone blocks written after the circuit | 8 | 375 s | 20.7 GB | ok |
| S3 same, 200 blocks | 8 | 672 s | 28.6 GB | **fails**: `(kernel) deterministic timeout` |
| S3 1000 blocks, and the three "written before" variants | | | | not run (cancelled) |
| S4 piston, 12 blocks | 1 / 2 / 3 / 4 | 2.2 / 1.3 / 1.9 / 2.0 s | 1.5 to 1.7 GB | ok |
| S4 hoppers, 1 item | 1 / 2 | 0.66 / 0.58 s | 1.3 GB | ok |
| S4 hoppers, 5 items | 1 / 9 / 17 | 0.62 / 0.86 / 1.11 s | 1.3 to 1.5 GB | ok |
| S4 lever pop | 1 | | | **stuck** at `Block.fluidBlock` |

Decision rule of the plan: keep the representation if S2 at 64 ticks is at most 2 minutes and
S3 is flat. S2 is 468 s at 8 ticks and does not finish at 16; S3 is not flat. **The
representation was replaced.**

## Blockers found, and what was done

1. **`Block.fluidBlock` is stuck in the kernel** (`Redstone/Defs/Block/Basic.lean:75` before the
   change: `(parse? b.attrs.fluid).getD AIR`, through `String.splitOn`). It is on the path of
   `destroyBlock` and `removeBlock`, so nothing that breaks a block could be evaluated.
   Fixed: `Block.fluidState` is generated from the block dump as a match on constructors
   (`tools/gen/gen_fluid.py`, which checks for every block state that it gives the attribute
   `fluid` back), and `fluidBlock` is `fluidState.createLegacyBlock`.
   `clearWaterlogged` (`Component/Piston.lean`) and `drained?`, `holdsWater`
   (`Component/Extra.lean`) use the generated `Block.waterlogged?` and `setWaterlogged`.
2. **The world as a chain of `Function.update`** (`Redstone/Defs/World/Basic.lean:35`, and the block
   entities at `Mechanics/Update.lean:86` and `:120`): a read walks every write made before
   it. This is what S3 measures. Fixed: `World` and `Level.blockEntities` are finite maps
   (`PosMap`), a binary trie on `Pos.key p = Nat.pair (zigzag x) (Nat.pair (zigzag y) (zigzag z))`.
   The trie has no empty subtree and a world stores no air, so equal contents are equal terms:
   `World` and `PosMap` have `DecidableEq`, and extensionality is a theorem (`World.ext`,
   `PosMap.ext`). The interface (`blockAt`, `set`, `empty`, the simp lemmas) is unchanged.
3. **One long evaluation does not scale, whatever the representation.** The kernel keeps every
   intermediate result of a declaration in its cache: memory grows with the length of the run
   (about 9 GB for every time the line goes on and off), and the clock fails at 8 ticks even after the
   change. Not fixed in the model: the remedy is the proof method below.
4. **Kernel evaluations must not run side by side.** Lean elaborates the theorems of a file on
   several threads. Four per-tick lemmas of the piston took 80 s of kernel time together on a
   busy node and 5.8 s on a quiet one, against 1.9 s when checked one after the other;
   sixteen lemmas of the clock took 863 s on a busy node against 9 s. `set_option Elab.async false` at the top
   of a proof file avoids it.
5. **The block entity type was compared by name** (`Mechanics/Update.lean:270`, on every
   `setBlock` of a block with a block entity). It reduced (15 ms), but it is now compared by
   constructor (`ctorIdx`).

Measured and left as they are:

* String equality works in the kernel, at about 10 ms per comparison of two block or item
  names. `itemMaxStackSize` costs 0.4 s per call; it is called when a hopper moves an item, and
  dominates the hopper ticks. Making items an enumeration would remove it.
  (Done since, without the enumeration: see "The item table" below.)
* The other comparisons of `Attrs.fluid` with a string (`Component/Supported.lean:62`, `:67`,
  `:101`, `Component/Extra.lean:227`, `:231`, `Component/AnalogSource.lean:204`,
  and the entity files) are not on the path of the probes.
  They reduce; `Block.fluidState` is there to replace them.
* `Container.redstoneSignal` used `Float32` (`Component/Container.lean`), which the kernel
  cannot evaluate, so a comparator that reads a container was not probed. Since then the
  function is exact: rational arithmetic that is rounded to single precision after each
  operation (`Redstone/Defs/Basic/Float32.lean`), which the kernel evaluates; see below.
* A runaway evaluation ends with `(kernel) deterministic timeout` after 10 minutes or more. It
  was not tried whether a larger `maxHeartbeats` moves that limit.

## After the changes

Same probes, same circuits.

| Probe | Ticks | Kernel time | Peak RSS | Result |
|---|---|---|---|---|
| S1 lever-lamp | 1 | 0.14 s | 1.1 GB | ok |
| S2 idle | 1 / 4 / 16 / 64 | 4 / 7 / 17 / 70 ms | 1.1 GB | ok, linear |
| S2 clock | 1 / 2 / 4 | 0.56 / 4.8 / 5.9 s | 1.3 / 1.7 / 1.9 GB | ok |
| S2 clock | 8 | 658 s | 26.5 GB | **fails**: `(kernel) deterministic timeout` |
| S2 clock | 16 / 32 / 64 | 131 / 130 / 140 s | 27.6 GB | **fails** the same way |
| S2 line | 1 / 2 / 4 | 7.9 / 7.0 / 6.7 s | 3.0 GB | ok |
| S2 line | 8 | 35.8 s | 10.6 GB | ok (was 468 s, 20.7 GB) |
| S2 line | 16 | 68.6 s | 19.6 GB | ok (was killed) |
| S2 line | 32 | | over 32 GB | **killed** by the memory limit of the job |
| S2 line | 64 | | | not run |
| S3 line, 8 ticks, 0 / 200 / 1000 unrelated blocks written after | 8 | 37.4 / 36.9 / 37.8 s | 10.6 / 10.8 / 11.4 GB | ok, **flat** |
| S3 same, written before | 8 | 35.3 / 36.2 / 38.3 s | 10.6 / 10.8 / 11.4 GB | ok, **flat** |
| S4 piston, 12 blocks | 1 / 2 / 3 / 4 | 1.0 / 1.0 / 1.8 / 1.8 s | 1.5 to 1.7 GB | ok |
| S4 hoppers, 1 item | 1 / 2 | 0.61 / 0.55 s | 1.3 GB | ok |
| S4 hoppers, 5 items | 1 / 9 / 17 | 0.55 / 0.82 / 1.11 s | 1.3 to 1.5 GB | ok |
| S4 lever pop | 1 | 0.11 s | 1.2 GB | ok (was stuck) |

The monolithic method is fine for a handful of ticks of a small circuit and nothing more. It
is what `Redstone/Props/Proof/Smoke.lean` uses (four theorems, 1.7 s of kernel time in all).

## S5: one lemma per tick

Each lemma states that one game tick, with its inputs, takes one level literal to the next:

```lean
theorem tick_k : beqL (Level.step (inputs applied to L_k)) L_{k+1} = true := by decide +kernel
```

`L_k` is a `def` whose body is the level written out as a term. `beqL` compares two levels
field by field (every field of `Level` except `entities` has `DecidableEq`; both entity lists
must be empty). Measured on a quiet node, with `Elab.async false`:

| Circuit | Lemma | Kernel time | Peak RSS |
|---|---|---|---|
| lever-lamp | the tick the lever is used; the next tick | 0.15 s for both | 1.1 GB |
| piston, 12 blocks | tick 1 (the blocks start moving) | 0.97 s | 1.5 GB |
| piston, 12 blocks | tick 2 | 0.12 s | 1.2 GB |
| piston, 12 blocks | tick 3 (the blocks arrive) | 0.72 s | 1.4 GB |
| piston, 12 blocks | tick 4 (nothing happens) | 0.06 s | 1.1 GB |
| piston, 12 blocks | the four lemmas in one file | 1.9 s | 1.5 GB |
| hoppers, 5 items | 16 lemmas, ticks 1 to 16 | 2.6 s in all, about 0.6 s for a tick in which a hopper is off cooldown | 1.4 GB |
| clock | 16 lemmas, ticks 3 to 18 | 9.0 s in all, 1.0 to 1.1 s for a tick in which a repeater switches | 1.5 GB |
| line | the tick the line goes on | 6.7 s | 3.0 GB |
| line | the tick the line goes off | 40.6 s | 8.9 GB |
| line | three ticks in which nothing happens | 0.4 s in all | 1.2 GB |
| line | 16 lemmas, ticks 1 to 16 (on, off, on, off) | 110 s in all: 7.5, 31, 9.3 and 60 s for the four switches | 8.9 GB |

The gate of the plan (the per-tick lemma of the 12-block piston within 60 s and 8 GB) is met
with a wide margin: at most 0.97 s and 1.5 GB.

Compared with the monolithic runs: the clock, which cannot be evaluated over 8 ticks at all,
costs about a second per active tick; the line over 16 ticks needs 8.9 GB instead of 19.6 GB,
and the number of ticks is not limited by memory (in one evaluation, 16 ticks fit in 32 GB and
32 do not). A failing tick is one failing lemma.

**Dust is the expensive block.** Switching 15 dust off is the worst case of the game's own wire
algorithm (every dust is recomputed many times), and it costs 30 to 60 s and 8.9 GB for that
single tick; switching it on costs 7 s. A theorem about a long dust line pays this for every
switch. Where and why the kernel spends that time was not profiled in the spike. It was
afterwards: see "Redstone dust: where the kernel time went" below, which also has the numbers
that hold now.

## What this does not show

The numbers above are evidence that the per-tick method is affordable. They are not a theorem
about a run of several ticks, and they do not reach every kind of circuit.

* **Nothing of the per-tick method is committed.** `beqL`, the lemma that makes it useful
  (`beqL a b = true → a = b`, or equality of the fields a statement reads), the `lit%`
  elaborator and the tick lemmas themselves existed only in untracked probe files of the spike
  (`.lake/spike/`), so the S5 table cannot be reproduced from the repository.
  `Redstone/Props/Proof/Smoke.lean` uses one evaluation per theorem, over at most 3 ticks. The
  comparison, its soundness lemma and the literal builder belong to the proof foundation
  (`Redstone/Props/Proof`), and its first deliverable should be those together with one end-to-end
  theorem of the repeater clock, with the 16-tick clock probe (about 9 s) kept in
  `Redstone/Props/Proof/` as a regression file.
  (Done since: `Redstone/Props/Proof/Checkpoint.lean` and `Tactic.lean`; the repeater clock is
  `Redstone/Props/Theorems/Basics/RepeaterClock.lean`.)
* **The lemmas were never joined.** (Done since: `Rules.steps_of_runs` and the
  `runSchedule_*` lemmas of `Redstone/Props/Proof/Checkpoint.lean` join them by the names of the
  checkpoints, without unfolding a literal; 2 to 5 ms per game tick.) The spike proved isolated facts
  `beqL (step L_k) L_{k+1} = true`. It did not derive from them a statement about the run, such
  as `rules.runSchedule s L0 = L_n` or the state of a block after `n` ticks. That step needs
  the soundness lemma, and whether the kernel unfolds the large literals again while rewriting
  along the tick lemmas was not measured.
* **Levels with entities have no route yet.** `beqL` requires both entity lists to be empty:
  an `Entity` carries a `Vec3` of `Float`, `Level` has no `DecidableEq`, and the kernel cannot
  compute with `Float` at all, so a tick that moves an entity is stuck however it is stated.
  This leaves out everything that works through entities: dropped items (item sorters fed by
  item entities, droppers and dispensers that eject), minecarts, primed TNT, projectiles, and
  any block that breaks while `block_drops` is on. Circuits that only move items between
  containers are not affected. Proving the others needs either entity physics in exact
  arithmetic, as `Container.redstoneSignal` is to get, or an abstraction of the entity; neither
  was tried, so for them the contingency of the plan is not ruled out.
* **Paths that `Smoke.lean` does not guard.**
  * A comparator that reads a container goes through `Container.redstoneSignal`. That was
    `Float32` when the spike was run, and stuck in the kernel. It is exact now, and
    `comparator_reads_hopper` in `Smoke.lean` guards it: a comparator reads a hopper with four
    stacks in it, three game ticks, and the whole of `Smoke.lean` still builds in 10 to 30
    seconds. The same function for a chest or hopper minecart (`Minecart.containerSignal`) was
    still `Float32` then; it uses the exact `Container.redstoneSignal` now
    (`Redstone/Defs/Entity/Minecart/Container.lean`).
  * `destroyBlock` raises the game event `minecraft:block_destroy`. Without a listener only the
    list of tickers is walked and neither the name nor the position (`Float`) is forced, which
    is why the lever that loses its support is provable. A sculk sensor in the level puts the
    `Float` position on the path; this was not probed.
  * A hopper that moves an item calls `itemMaxStackSize` (a scan over item names, 0.4 s) and
    compares with `"minecraft:air"`; it reduces, and dominates the hopper ticks.
    (No longer: see "The item table" below; `Smoke.lean` now guards it.)

## The recipe

For a theorem about a concrete circuit:

1. **File.** Under `Redstone/Props/Theorems/<Unit>/` (or `Redstone/Props/Lemmas`, `Redstone/Defs/Spec`,
   `Redstone/Props/Proof`): every file there is built by `lake build` without being imported
   anywhere. Start it with

   ```lean
   import Redstone.Defs.Mechanics.Dispatch
   import Redstone.Defs.Mechanics.Input
   import Redstone.Defs.Axioms

   set_option Elab.async false
   ```

   The probes and `Redstone/Props/Proof/Smoke.lean` are plain files, not `module`s; `decide +kernel`
   inside a `module` file was not tried.
2. **Initial level.** Write it as a term: `World.ofList [(pos, block), ...]` for the blocks,
   `PosMap.ofList [(pos, blockEntity), ...]` for the block entities, the tickers in ticking
   order, and `lightWorld` equal to `world`. Write block states with their constructors
   (`.lever ⟨.floor, .north, false⟩`), not with `Block.parse?`: parsing is string processing.
   This is a raw load, as the test harness does it; say in the theorem what is assumed.
3. **Short runs: one evaluation.** For up to a few ticks of a small circuit:

   ```lean
   theorem lever_lights_lamp :
       (rules.runSchedule [[.use ⟨0, 1, 0⟩ .up]] leverLamp).blockAt ⟨1, 1, 0⟩ = .redstoneLamp ⟨true⟩ := by
     decide +kernel

   assert_standard_axioms lever_lights_lamp
   ```

   The statement must be decidable and closed: equalities of blocks, block entities, numbers,
   lists of them, joined by `∧`. Do not bind the level with `let` inside the statement; give it
   a `def`. Always assert `overflow = false`.
4. **Longer runs: one lemma per tick.** Produce the level after each tick as a literal, and
   prove each step by a Boolean comparison:

   ```lean
   def L0 : Level := ...                       -- the initial level
   def L1 : Level := ...                       -- printed by the model, see below
   theorem tick1 : beqL (rules.stepWith [.use ⟨0, 1, 0⟩ .up] L0) L1 = true := by decide +kernel
   theorem tick2 : beqL (rules.stepWith [] L1) L2 = true := by decide +kernel
   ```

   The statement about the circuit is then read off the last literal, or follows by rewriting
   along the lemmas once the comparison is known to imply equality. That lemma, and `beqL`
   itself, belong to the proof foundation (`Redstone/Props/Proof`) and are not in the repository
   yet; the spike used the comparison only, and did not do the rewriting. Both levels must be
   without entities.
5. **Literals.** `Level` has `Repr`, and what it prints is a term: a world prints as
   `Redstone.World.ofList [...]`, a block entity map as `Redstone.PosMap.ofList [...]`. So
   `#eval IO.println (repr (rules.stepWith inputs L0))` prints `L1`, to be pasted. Proof fields
   print as `_` (the bounds of an `IntRange`, in a repeater's delay): replace ` := _` by
   ` := by decide`. The spike did both steps with a small term elaborator that evaluates a
   closed term with compiled code and elaborates what `repr` prints:

   ```lean
   open Lean Elab Term Meta in
   elab "lit% " e:term : term <= ty => do
     let e ← elabTermEnsuringType e ty
     synthesizeSyntheticMVarsNoPostponing
     let e ← instantiateMVars e
     let str ← unsafe evalExpr String (mkConst ``String) (← mkAppM ``reprStr #[e])
     match Parser.runParserCategory (← getEnv) `term (str.replace ":= _" ":= by decide") with
     | .ok stx => elabTermEnsuringType stx ty
     | .error e => throwError e
   ```

   `def L1 : Level := lit% (rules.stepWith inputs L0)` then needs no pasting. The literal is
   not trusted: it is only the right-hand side of a lemma that the kernel checks.
6. **Budget.** Per tick-lemma, at 1.5 GB: about 0.1 s when nothing happens, 0.5 to 1 s for a
   lever, a repeater, a piston event or a hopper moving an item. For dust: about 0.2 s for
   every time a dust changes its power, which is 3 s to switch 15 dust on and 13 s and 5 GB to
   switch them off (each dust is changed several times then); keep dust lines short or count
   on it. One lemma per tick, one file per circuit; files are built in parallel by Lake,
   lemmas within a file one after the other.
7. **Axioms.** End every theorem with `assert_standard_axioms name`
   (`Redstone/Defs/Axioms.lean`). It fails the build on anything beyond `propext`,
   `Classical.choice` and `Quot.sound`.

What does not work, so do not try it for ticks: plain `decide`, `rfl`, `simp` or
`with_unfolding_all` (they evaluate in the elaborator, which is far slower), and one evaluation
over tens of ticks.

## What the model must keep

`Redstone/Props/Proof/Smoke.lean` is built by CI and proves, by evaluation: a lever lights a lamp; a
lever breaks when its support is destroyed; a sticky piston extends and moves a block; an item
moves from a hopper to the hopper below; three items do, one by one; a stack of ender pearls
fills up to sixteen and the next pearl starts a new stack; a line of 15 redstone dust goes on
and off. A change to the model that puts a `Float`, an opaque
or well-founded definition, or string parsing on the path of a block tick makes that file fail
or slow down. In a level without scheduled fluid ticks, with `random_tick_speed` zero and
`block_drops` off, the block path must stay free of them.

## The item table

Measured after the spike, on the model at `3e6d3c3d` and on the same model with the change
described here. `lake test` is unchanged: 9826 of 9826 scenarios.

**What was slow.** `itemMaxStackSize` was two scans, `List.contains` over the 248 names of the
items that stack to 1 and the 68 that stack to 16. The kernel has no fast strings: a string
literal unfolds to the list of its bytes, so a scan unfolds every name of the table. And it
was not only paid in the ticks in which an item moves: in the hopper pair of the probes the
average over all game ticks was 0.35 s, with the slowest tick at 0.6 to 0.7 s.

**What was changed.** The table is a binary search tree on a natural number
(`Redstone/Defs/Basic/ItemKey.lean`): `itemKey` packs the bytes of the name into one number, as
digits in base 256 below a leading 1, and the lookup compares number literals, one or two on
each of the nine levels of the tree, which the kernel does natively. `itemKey` is injective (`itemKey_injective`), so there are no
collisions to handle and no final comparison of names. The generator writes the list of names
and the tree side by side (`Redstone/Defs/Block/Generated/Items.lean`, by
`tools/gen/gen_blocks.py`), and `Redstone/Props/Lemmas/ItemStackSize.lean` proves, for every string,
that the lookup is a scan of the list: `itemMaxStackSize id = (itemStackSizes.lookup id).getD 64`.
`ItemStack` still names its item by a `String`; no type changed.

Primitives, each one `decide +kernel`, kernel time by the profiler (a trivial `decide +kernel`
is about 3 ms):

| Probe | Before | After |
|---|---|---|
| `itemMaxStackSize "minecraft:redstone" = 64` (not in the table) | 458 ms | 4.2 ms |
| `itemMaxStackSize "minecraft:ender_pearl" = 16` | 409 ms | 3.1 ms |
| `itemMaxStackSize "minecraft:diamond_sword" = 1` | 130 ms | 3.2 ms |
| `(ItemStack.of "minecraft:redstone" 3).maxStackSize = 64` | 482 ms | 4.3 ms |
| `(ItemStack.of "minecraft:redstone" 3).isEmpty = false` | 3.0 ms | 3.0 ms |
| `isSameItemSameComponents` of two stacks of redstone | 4.6 ms | 3.8 ms |

Hopper above hopper, both pointing down, the upper one with a stack in its first slot: one
lemma per game tick between level literals, until the upper hopper is empty and for a few
ticks more. Both hoppers move items here (the upper one pushes, the lower one pulls), two
items every 8 ticks. The comparison is of `world`, `blockEntities`, `blockEntityTickers`,
`gameTime`, `overflow` and the number of scheduled ticks. The times are wall time of the lemma
commands on a compute node (4 cores, `Elab.async false`, nothing else in the job), so they
include the elaboration of the statement, a few milliseconds per lemma:

| Probe | Lemmas | Before: all, slowest | After: all, slowest |
|---|---|---|---|
| 1 piece of redstone | 16 | 5.5 s, 0.61 s | 0.95 s, 0.13 s |
| 5 pieces of redstone | 48 | 17.6 s, 0.65 s | 2.9 s, 0.12 s |
| 64 pieces of redstone | 520 | 180 s, 0.68 s | 33 s, 0.12 s |
| 16 ender pearls (a full stack of them) | 136 | 48 s, 0.76 s | 10.8 s, 0.17 s |

That is about 0.35 s per tick before and 0.06 s after, on average over all ticks. A full
stack of 64 going through a hopper is half a minute of kernel time; the number of items no longer limits a hopper theorem. Every lemma depends on the three standard axioms
only. What the remaining 60 ms of a hopper tick are spent on was not profiled.

**The emptiness test was measured and left as it is.** `ItemStack.isEmpty` compares the name
of the item with `"minecraft:air"`. That is a single comparison, and the kernel decides it on
the first byte that differs (all item names start with `minecraft:`, so on the eleventh byte
or soon after it), without unfolding the rest of the name. Comparing keys instead means computing `itemKey` of the whole
name. Over 316 stacks of different items, each seen for the first time: 582 ms with the
comparison of names (1.8 ms per stack), 859 ms with keys (2.7 ms per stack). For a stack the
kernel has met before in the same evaluation both are cached (12 ms for 300 calls, either
way). So the key would make it slower.

**What this does not change.** The model still compares item names as strings wherever it
asks whether two stacks hold the same item (`isSameItemSameComponents`), and the other tables
indexed by item names (fuels and cooking recipes, the items a dispenser treats specially) are
still lists of names. A comparison costs a few milliseconds and a scan costs about a
millisecond for every name of its list; none was on the path of these probes. `itemKey` and
`ItemTable` are there for the ones that turn out to matter. The probe files are not in the
repository (they need the level literals and the comparison of the proof foundation). The two
new hopper theorems of `Redstone/Props/Proof/Smoke.lean` run the lookup in CI: they check its
results, and like the rest of that file they have no time limit, so a lookup that became slow
again would show as a slower build (0.25 s and 0.17 s of kernel time now), not as a failure.

## Redstone dust: where the kernel time went

Measured after the spike, on `origin/main` at `3e6d3c3d`, with the question the spike left
open: why does a tick of redstone dust cost the kernel 30 times what a tick of a piston costs?

### How it was measured

The circuit is the line: a lever on a stone floor and `n` dust in a row. One theorem per
switch, `decide +kernel`, `Elab.async false`, on a quiet compute node; kernel time is the
profiler's `type checking` time of the theorem, memory the peak resident set of `lean`
running the file (about 1.1 GB of it is the imported library).

Two tools found everything below, and both work on any circuit:

* `set_option diagnostics true` with `set_option diagnostics.threshold 300` makes Lean print,
  for each theorem, how many times **the kernel** unfolded each definition
  (`[kernel] unfolded declarations`). It is a profile by call count.
* Counts are not time: a definition whose body is large costs more to unfold. So each
  operation was also timed by itself: a theorem that applies it to 90 or 2000 different
  arguments (`((List.range 2000).map f).sum = <number>`), next to one that does not.

### What the kernel does with the model

Three facts about the kernel explain every finding.

1. **Unfolding copies.** To evaluate `f a` the kernel substitutes `a` in the body of `f`,
   which builds anew every part of the body in which the parameter occurs. A definition that
   is one large `match` or one large `if` tree on its argument is copied whole each time it is
   called, however little of it is used.
2. **A record update is a chain.** `{ l with x := v }` is `⟨l.a, l.b, …, v, …⟩`: the other
   fields are the unevaluated projections of the old record. After `n` updates that do not
   touch `a`, reading `a` walks through all `n` of them, and the kernel does this again on
   every read: it remembers the value of a term only when it meets the term as a whole (as
   the thing a `match` inspects or a projection is taken from), not when it passes it on the
   way to the value of another term.
3. **Results are remembered by term, not by value.** `f (l.blockAt p)` and `f (l'.blockAt q)`
   are evaluated separately even when both blocks are air. `f (.plain .air)` twice is
   evaluated once.

### Findings

Cost of one call, before the changes (kernel time):

| Operation | Cost | Why |
|---|---|---|
| `Block.attrs b` (so `isConductor`, `isAir`, `isFaceSturdy`, ...) | 2.0 ms | `attrRecord` was one definition: a binary search over 3675 records, copied whole on every call (fact 1) |
| `b.is id` | 0.66 ms | `Block.id` (a match over the 300 kinds of block, then one over the 760 blocks without properties) and two `BlockId.ctorIdx` (1167 cases each) |
| `env.block b`, the behaviour of a block | 0.3 to 0.5 ms | `blockBehaviour` is a match with 300 alternatives that all mention `b`: copied whole (fact 1), for every cell that is read (fact 3) |
| a read of a block after `n` changes of the level that changed no block | grows with `n` | fact 2: `Level.world` was unfolded 647,900 times in the tick that switches 15 dust off, for 14,102 reads. 12,000 neighbour updates in empty air did not finish within a minute |
| `Block.AIR` | 0.06 ms | it was `Block.default .air`, a match over 1167 block ids, and every read of an empty cell gives it |

The game's algorithm is what multiplies them. Each time a dust changes its power, it sends
neighbour updates around itself and around its six neighbours: 42 updates, of which about ten
reach dust (six of them the dust that changed), and each of those computes the power again
(`calculateTargetStrength`: about 22 block reads and 13 signal queries); the change also sends
6 shape updates. Lighting a line of `n ≤ 15` dust changes a block `n` times. Switching it off
changes blocks 22, 44 and 64 times for 3, 7 and 15 dust: the power goes down by two at a time,
so the dust `k` cells from the lever is changed `⌈(16 − k) / 2⌉` times. For 15 dust that is
2688 neighbour updates, of which 616 reach dust and compute the power again, and 384 shape
updates (the lever adds 12 and 6). **The kernel time is proportional to the number of
changes**: 0.45 s for each before, 0.2 s now.

### What was changed

Every change leaves the functions equal to what they were; where a definition changed, a
theorem says so. `lake test` is unchanged: 9826 of 9826 scenarios.

| Change | Where | 15 dust off, kernel time with it |
|---|---|---|
| (before) | | 30.1 s |
| `attrRecord` cut into definitions of three levels of the binary search each | `tools/gen/gen_blocks.py`, `Block/Generated/Attrs.lean` | 22.6 s |
| `Level.pinWorld` (`pinWorld_eq : l.pinWorld = l`) once per step of the neighbour updater, which cuts the chain of fact 2 (replaced since by `Level.mapUpdater`, which cuts the chain of every field: see "Stored expressions" below); dust asks `isWire b` (`isWire_eq_is`), a match on the constructor, instead of `b.is .redstone_wire`; `Block.AIR` written as `.plain .air` (`AIR_eq_default`); the comparisons of `attrRecord` are `Nat.blt`, one unfolding away from `Nat.ble`, which the kernel computes natively | `Mechanics/Update.lean`, `Component/Dust.lean`, `Block/Basic.lean`, generator | 18.1 s |
| `Rules.env` looks up the behaviour through `Block.pinned` (`pinned_eq : b.pinned f = f b`): for a block without properties, `f` is applied to the block written out, so the table is evaluated once for air and once for stone (fact 3) | `Block/Basic.lean`, `Mechanics/Behaviour.lean` | 15.7 s |
| `Block.isConductor` through `Block.pinned` | `Block/Basic.lean` | 13.0 s |

Measured and **not** kept:

* In the dust component and the signal queries, each within 0.3 s of the 13.6 s of the probe
  they were tried in: `max` computed with native arithmetic, so that the result is a number
  and not a term to be evaluated again; the hash-set order of the dust's updates by insertion
  sort instead of 16 filters; `canSurviveOn` testing for a hopper by constructor.
* `World.blockAt` reading the trie at a key evaluated to a number, with the trie taken out of
  the world first, which makes two reads of a cell of the same world the same term: the kernel
  then walks the trie 2,711 times instead of 13,550, and the tick was slower (14.5 s).

So neither the trie nor anything in `Component/Dust.lean` or `Mechanics/Power.lean` is where
the rest of the time goes.

### Numbers

The probes of the spike, same files before and after (the statement lists the 16 blocks of the
line, `overflow`, the scheduled ticks and the game time; on and off are two theorems of one
file, so the memory is that of both):

| Dust | On, before | On, after | Off, before | Off, after | Memory, before | Memory, after |
|---|---|---|---|---|---|---|
| 3 | 1.2 s | 0.51 s | 8.6 s | 3.9 s | 4.3 GB | 2.9 GB |
| 7 | 3.2 s | 1.3 s | 22.1 s | 8.2 s | 7.0 GB | 4.1 GB |
| 15 | 6.5 s | 2.9 s | 30.1 s | 13.0 s | 9.6 GB | 5.2 GB |

After the changes, one theorem per file, stated as in `Redstone/Props/Proof/Smoke.lean` (the world
after the tick is the expected world, and `overflow = false`):

| Dust | On | Off |
|---|---|---|
| 3 | 0.52 s, 2.1 GB | 3.9 s, 2.9 GB |
| 7 | 1.4 s, 2.3 GB | 8.5 s, 4.1 GB |
| 15 | 3.0 s, 2.7 GB | 13.1 s, 5.1 GB |

Single operations, 90 calls on the cells around the lit line, in ms:

| 90 calls of | Before | After |
|---|---|---|
| `blockAt`, then `isConductor` | 297 | 97 |
| `(env.block b).signal` | 485 | 248 |
| `signalAt` under `Dust.muted` | 511 | 201 |
| `directSignalTo` | 801 | 339 |
| `bestNeighborSignalAt` | 2660 | 666 |
| `Dust.incomingWireSignal` | 1490 | 433 |
| `Dust.targetStrength` | 3210 | 845 |
| `Dust.connectionState` | 2330 | 991 |
| `Dust.hashSetOrder` | 716 | 735 |

The aim was 10 s and 3 GB for switching 15 dust off. **It was not reached: 13 s and 5.1 GB.**

### What is left

Of the 13 s, timing each kind of step by itself (the three add up to slightly more than the
tick): about 8.5 s are the 616 neighbour updates that reach dust (13.8 ms each, of which
9.4 ms compute the power), 2.7 s the 2084 that reach air, stone or the lever (1.3 ms each),
and 2.5 s the 64 changes themselves, each with its six shape updates (39 ms). No single
definition stands out any more; the kernel unfolds 3.7 million definitions in that tick, at
3.5 µs each. What the counts show, none of it in the dust component:

* **Positions.** `Pos.step` is a record update, so a position reached by a walk of steps is a
  chain (fact 2): `Pos.z`, `Pos.y` and `Pos.x` are unfolded 210,000 times for 9,346 keys.
  Arithmetic in `ℤ` and `Pos.key` (`Nat.pair`, with its `Decidable` comparison) are roughly
  400,000 more. A `Pos.step` that matches on the position would cut the chain, but then
  `p.step d` no longer unfolds for a variable `p`, which lemmas about arbitrary positions may
  want; not done.
* **The monads.** Each step of the updater's loop is about a dozen binds of `ReaderT` over
  `StateT`: 450,000 unfoldings (`bind`, `pure`, `monadLift`, `Prod.casesOn`, ...).
* **Decisions.** `ite`, `dite`, `decide`, `Bool.casesOn`: 700,000 unfoldings. Every `if` on a
  comparison of numbers goes through its `Decidable` instance.
* **Terms that are evaluated twice.** `max a b` gives back the term `a` or `b`, not its
  value, and the kernel then evaluates it again without looking it up (fact 2): `signalAt` is
  unfolded 7,392 times for 3,696 queries. The second evaluation is cheap, because everything
  inside it is remembered; computing the maximum natively did not help.

### What to keep in mind when writing the model

* A function that every block read goes through must not be one large `match` or `if` on a
  parameter that occurs in all its branches. Cut it into definitions (`attrRecord`), or make
  the branches closed.
* Compare blocks by constructor (`match b with | .hopper _ => …`), not by `b.is .hopper`,
  on any path that runs for every neighbour.
* A loop that changes the level many times should not do it with `{ l with … }`: take the
  level apart and put it together again from its parts, as `Level.mapUpdater` does for the
  neighbour updater, so that the fields the loop does not touch stay the terms they were.
* A state that is computed from the level must be written out before it is compared or
  stored (`Block.strict` and `Strict` in `Redstone/Defs/Mechanics/Update.lean`; "Stored
  expressions" below). `Level.setBlock` and the shape updates do it for redstone dust and for
  rails. A new kind of block whose state is computed from its surroundings needs a case in
  `Block.strict`.
* Apply an expensive function of a block through `Block.pinned` if it is asked of every cell.
* A `decide +kernel` that the kernel rejects does not fail quickly: Lean then evaluates the
  statement in the elaborator to explain the failure. Seen here with a statement about a
  definition that had an elaboration error: for a tick of 15 dust the build ran out of 48 GB.
  Check that the file has no other error, and the expected values with `#eval`, first.

## Stored expressions: the game ticks the kernel could not check

Measured on the model at `24757c86` and on the same model with the changes described here.
`lake test` is unchanged: 12237 of 12237 scenarios.

The theorem units met five game ticks that the kernel did not get through at all, in circuits
whose compiled evaluation takes no time, and each of whose parts the kernel evaluates in
milliseconds. All five get through with the same change, and what stopped them is not the
cost of evaluation.

### What was stuck

One probe file per case, `checkpoints (timing)`, on a compute node; the probe is stopped when
the resident memory of `lean` passes 12 GB. "Step" is the kernel evaluation of the game tick.

| Game tick | Before | After |
|---|---|---|
| a stone block is set above the lower dust of a diagonal step, lever on (`Wire/DiagonalCut`) | deterministic timeout, 4.6 GB | 0.43 s, file 1.5 GB |
| a dust dot is clicked into a cross with four lamps next to it (`Wire/DotCross`) | deterministic timeout, 6.6 GB | 0.28 s, file 2.3 GB |
| the two-repeater dust loop, the block of redstone removed after one game tick (`Clock/RepeaterLoop`) | stopped at 12 GB (the unit reported more than 64 GB) | 3.2 s, file 3.1 GB |
| a rail T-junction, the lever used by a player (`RailMisc/RailJunction`) | stopped at 12 GB | 0.29 s, file 1.4 GB |
| the sticky piston clock with climbing dust, first game tick (`PistonBasic/StickyPistonClock`) | stopped at 12 GB | 3.6 to 4.4 s, file 3.3 GB |

The two that still take seconds are honest work: in each, two connected pieces of dust lose
their source and go down in thirteen steps, 26 changes of dust.

### The cause

The kernel evaluates lazily and stores a term as it is. `Level.setBlock p b` puts the
*expression* `b` into the world. For most blocks that expression is short
(`.redstoneLamp ⟨true⟩`). For redstone dust and for rails it was the computation of the state:
`.redstoneWire (Dust.connectionState l s p)`, `Rail.setShape state (placeShape l …)`, with
the whole level `l` inside.

Reading such a block is cheap: the kernel remembers what an expression evaluates to. What is
not cheap is comparing it with another expression of the same kind, and the model compares
blocks all the time (`Level.setBlock` does nothing if the block is already there, a shape
update is dropped if the state does not change, a rail keeps its shape if it chooses the same
one). In three of the five game ticks (the diagonal step, the click, the junction) the model
shows what happens: a state computed from the level is computed a second time in the same
game tick, from the level that holds the first result, and the two are compared. For the
loop and the piston clock the comparison that got stuck was not traced; they get through, or
not, with the same switch (see below).

This was isolated in a probe with the dust of `DotCross`: `a` is
`Dust.connectionState l (crossState 15) p`, stored raw in the level; `b` is what
`Dust.updateShape` then answers to a shape update from a lamp. Each line is one
`decide +kernel`:

| Statement | Kernel |
|---|---|
| the four sides and the power of `b`, read one by one | 0.17 s |
| `b = cross`, the value written out | 0.17 s |
| `b = l.blockAt p`, the stored expression | stopped at 6 GB |
| the same after `b.strict` (below) | 0.17 s |
| two such expressions computed from two unrelated levels | 0.14 s |

So evaluation is not the problem, and an expression against a written-out value is not
either. The likely reason for the third line is in how the equality test of a structure is
derived. `deriving DecidableEq` writes, for `RedstoneWire` as for every structure,

```lean
if h : a.east = b.east then h ▸ (if h : a.north = b.north then h ▸ … ) else isFalse …
```

and `h ▸ e` is `Eq.ndrec`: the kernel reduces it only when the proof `h` is, definitionally,
`rfl`, which it checks by testing whether the two field *expressions* are definitionally
equal. That test is not evaluation: it does not use the table of evaluated terms in the same
way, and for two applications of the same function it first compares the arguments. Here the
arguments are levels, one of them the result of a long computation on the other.

### What was changed

Every change leaves the functions equal to what they were, and a theorem says so for each.

* **`Strict` and `Block.strict`** (`Redstone/Defs/Mechanics/Update.lean`). `Strict.nat n k`,
  `Strict.pos p k`, `Strict.wire s k`, …, `Block.strict b k` are `k` applied to the first
  argument (`Strict.nat_eq`, …, `Block.strict_eq`), written so that the kernel hands `k` the
  value in constructors: each is a `match` on the value that rebuilds it. A number is the one
  exception: `k` gets the literal before it plus one (`14 + 1`), a closed term that the kernel
  evaluates in one step, which is not the literal `15` of a level that is written by hand or
  by `checkpoints`. So a state has two forms, and what the kernel remembers for one it does
  not know for the other; this costs a little time and nothing else. `Block.strict` takes
  redstone dust and the rails apart field by field and passes every other block on as it is.
* **`Level.setBlock` writes its block out** before anything else, and **a shape update
  writes out the state the block answers with** before it is compared (`Core.setBlock`,
  `Core.executeShapeUpdate`). The world then holds dust and rails written out, and every
  comparison has a written-out value on one side. Dust (a click) and the rails
  (`RailState.place`) also write the state out themselves before their own comparison.
  This is what unblocks the game ticks: with `Block.strict` and `Strict.wire` made the
  identity and everything else in place, the four that were tried again (the diagonal step,
  the loop, the junction, the piston clock) are stuck as before.
* **`Level.setBlock` and the neighbour updater write out their positions**: the position of
  `setBlock`, of every update the updater accepts (`NeighborUpdate.strict` in
  `enqueueUpdate`) and of every neighbour it tells (`runNext`). The reactions of the blocks
  then compute with positions that are three numbers, not with the walk that led there. This
  is not needed to get the game ticks through; it is for the cost of dust (below).

**`Level.scheduleTick` is as it was.** The clock unit suspected it: the repeater of the loop
asks for its tick at each of the thirteen steps, and the function reads the level twice.
Storing the tick written out (position, due time, priority, counter) was implemented and
measured: the game tick of the loop takes 3.2 s with it and 3.1 s without, the line of 15
dust 10.7 s with it and 11.0 s without, which is within what two runs of one file differ by.
So it was taken out again, and the lemmas about scheduling stand as they were.

Not done: a case of `Block.strict` for every block. A block whose component stores a state
computed from the level without a case there is passed on as an expression, as before. Fences,
walls, panes, stairs and tripwire compute their state from their neighbours; none of them was
in a circuit that got stuck, and none was measured. Doing it for all blocks means generating
the function with the block states (`tools/gen/gen_blocks.py`).

### Redstone dust, round two

The line of 15 dust, the lever used before game ticks 1 and 3, `checkpoints (timing)`. The
model of `origin/main` and the model with the changes were built and measured in one job on
one compute node, three runs each, one after the other:

| | On | Off | Peak memory of the file |
|---|---|---|---|
| before | 3.10, 3.18, 3.34 s | 13.6, 13.7, 14.5 s | 5.5 GB |
| after | 2.71, 2.81, 2.98 s | 10.3, 10.4, 10.9 s | 5.1 GB |

That is 0.16 s for every time a piece of dust changes its power, where it was 0.21 s, and
0.4 GB less. The times are those of the command and depend on what else runs on the node:
the same file took 10.7, 11.0 and 11.9 s to switch off in three other jobs, and once 20 s on
a busy node. So the steps in between, which were measured in separate jobs, are only
indications: 13.8 s with block states and positions written out and the updater as it was;
14.4 s with everything but the written-out positions (in a job in which switching on took
3.0 s, so the node was not busy). They suggest that the two steps need each other: the
written-out positions gain little alone, and `Level.mapUpdater` and `Block.pinned` gain
little without them.

* **`Level.mapUpdater`.** The counts of the kernel (`set_option diagnostics true`) showed
  19 of the 35 fields of `Level` unfolded 11,054 times each in the game tick that switches
  the line off, and six more two or three times as often: 354,000 unfoldings of field
  projections. That is fact 2 of "Redstone dust: where the kernel time
  went": the updater changes the level about four times for each of the 2752 updates it
  delivers, each time with `{ l with … }`, which leaves every other field as the projection
  of the level before. After 11,054 such changes a field that none of them touched is 11,054
  projections away from its value, and the comparison of the level at the end of the game
  tick walks that way once for each field. `Level.pinWorld` cut this chain for the world
  only. `Level.mapUpdater` takes the level apart and builds it again from its parts with the
  three fields of the updater replaced (`mapUpdater_eq`), so the other fields stay the very
  terms they were; `enqueueUpdate` and the loop of the updater use it (`enqueueUpdate_eq`,
  `runUpdatesLoop_succ` are the functions as they were), and `pinWorld` is gone.
* **`Block.pinned` passes redstone dust on as its constructor applied to the state found.**
  With the world written out, that is the dust written out, so the table of behaviours is
  looked up once for each state of a piece of dust and not once for every read
  (`Redstone/Defs/Block/Basic.lean`).

Where the 10.3 s go was not timed step by step again. By the counts, no definition of the
model stands out: 2.5 million unfoldings, the largest groups being the decisions
(`ite`, `dite`, `decide`, `Bool.casesOn`: 490,000), the monads (`bind`, `pure` and the
plumbing of `ReaderT` over `StateT`: 350,000) and the trie (`Trie.get`: 85,000 steps for
13,551 reads). The memory was not looked into: the peak is the same 5.1 GB with a quarter
fewer unfoldings, so it is not proportional to them.

### What the theorem units get

* The five game ticks are theorems now: `set_cuts`, `set_cuts_powered` and `restored_near`
  (`Wire/DiagonalCut`), `direct_lamps` (`Wire/DotCross`), `pulse_alternates` and `pulse_cycle`
  (`Clock/RepeaterLoop`), `used_on_north`, `used_off_again` and `use_eq_set`
  (`RailMisc/RailJunction`), `climbing_runs`, `climbing_dust` and `climbing_cycle`
  (`PistonBasic/StickyPistonClock`).
* The budget for dust in `Redstone/Props/Proof/README.md` holds with 0.16 s in place of 0.2 s for
  every change of power.
* A game tick that does not finish although its parts are fast is most likely a comparison of
  two stored expressions. Look for a state that a component computes from the level and
  passes to `Level.setBlock` or returns from `updateShape`, and give its block a case in
  `Block.strict`.

## The cost of a checkpoint, measured again

After the theorem files had grown to 236, every proof file was measured alone
(`docs/theorem-build-times.md`). A game tick in which nothing happens cost a second in a level
of 227 blocks, and the game tick was 2 ms of it: the rest was the kernel building the worlds
of two checkpoints from their lists of cells, in every lemma, and comparing them. Checkpoints
are now written with their worlds as constants, tries in constructors, shared between the
checkpoints with the same blocks (`Level.withWorlds`, `World.ofTree` in
`Redstone/Props/Proof/Checkpoint.lean`), and such a tick costs 10 ms. The numbers of this file for
ticks in which something happens still hold: that cost is the evaluation of the model, and
redstone dust is still what is expensive in it.
