import Redstone.Defs.Mechanics.Input
import Redstone.Props.Proof.Base

/-!
# Checkpoints: comparing levels, and joining the ticks of a run

A theorem about a run of many game ticks is not proved by one evaluation: the kernel keeps
every intermediate result of a declaration, so time and memory grow with the length of the run
(`docs/proof-feasibility.md`). It is proved tick by tick, between levels that are written out
as terms (*checkpoints*). This file has the two things that make that sound and cheap:

* `Level.beqBlocks`, a Boolean comparison of two levels that the kernel can evaluate, and
  `Level.eq_of_beqBlocks`: when it answers `true` the levels are equal. `Level` itself has no
  decidable equality, because an entity carries `Float` coordinates; the comparison therefore
  asks that neither level has an entity, and compares every other field, the random number
  generator included.
* The lemmas that join per-tick equations into an equation about the run
  (`Rules.runSchedule_take_succ`, `Rules.runSchedule_of_take`). They are applied to the *names*
  of the checkpoints. The kernel checks such a step by comparing the names, so joining `n`
  ticks costs `n` small proof terms and never evaluates a level again. This was measured: see
  `Redstone/Props/Proof/README.md`.

The per-tick equations and the checkpoint literals are produced by the command `checkpoints`
(`Redstone.Proof.Tactic`). What that command needs to be cheap is here too:

* A checkpoint is `Level.withWorlds rest world lightWorld`: the two worlds are constants of
  their own, shared by all the checkpoints with the same blocks, and `rest` is the level
  without them. `Level.eq_withWorlds` proves a level equal to a checkpoint from one equation
  for each world and the comparison of everything else (`Level.beqRest`).
* A world constant is `World.ofTree t h`: the trie of its cells written out in constructors,
  with the proof `h`, checked once when the constant is defined, that it is the trie of a
  world (`World.treeOk`). The kernel reads such a world as it is written; a world given as
  `World.ofList [...]` is built again, cell by cell, in every lemma that reads it, and that
  was most of what a game tick cost in a level of a hundred blocks
  (`docs/theorem-build-times.md`).
* `World.beq` compares two worlds node by node (`World.eq_of_beq`).

Left out: levels with entities. A tick that moves an entity computes in `Float`, which the
kernel cannot evaluate, and `beqBlocks` rejects such levels.
-/

namespace Redstone

namespace Trie

variable {α : Type}

/-- `WF` as a Boolean: the trie has no empty subtree. -/
def wfb : Trie α → Bool
  | leaf => true
  | node l v r =>
    l.wfb && r.wfb &&
      !(match l, v, r with
        | leaf, none, leaf => true
        | _, _, _ => false)

theorem wf_of_wfb : ∀ {t : Trie α}, t.wfb = true → t.WF
  | leaf, _ => trivial
  | node l v r, h => by
    simp only [wfb, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨wf_of_wfb h.1.1, wf_of_wfb h.1.2, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩
    exact absurd h.2 (by simp)

/-- Every value of the trie satisfies `p`. -/
def allValues (p : α → Bool) : Trie α → Bool
  | leaf => true
  | node l v r =>
    (match v with
      | none => true
      | some x => p x) && l.allValues p && r.allValues p

theorem of_allValues {p : α → Bool} :
    ∀ {t : Trie α} {k : ℕ} {x : α}, t.allValues p = true → t.get k = some x → p x = true
  | leaf, _, _, _, hg => by simp at hg
  | node l v r, 0, x, h, hg => by
    simp only [get_node_zero] at hg
    subst hg
    simp only [allValues, Bool.and_eq_true] at h
    exact h.1.1
  | node l v r, k + 1, x, h, hg => by
    simp only [allValues, Bool.and_eq_true] at h
    rw [get_node_succ] at hg
    split at hg
    · exact of_allValues h.1.2 hg
    · exact of_allValues h.2 hg

/-- Comparison of two tries, node by node, with `eq` on the values. -/
def beqWith (eq : α → α → Bool) : Trie α → Trie α → Bool
  | leaf, leaf => true
  | node l v r, node l' v' r' =>
    (match v, v' with
      | none, none => true
      | some x, some y => eq x y
      | _, _ => false) && l.beqWith eq l' && r.beqWith eq r'
  | _, _ => false

theorem eq_of_beqWith {eq : α → α → Bool} (heq : ∀ x y, eq x y = true → x = y) :
    ∀ {t t' : Trie α}, t.beqWith eq t' = true → t = t'
  | leaf, leaf, _ => rfl
  | leaf, node .., h => by simp [beqWith] at h
  | node .., leaf, h => by simp [beqWith] at h
  | node l v r, node l' v' r', h => by
    simp only [beqWith, Bool.and_eq_true] at h
    obtain ⟨⟨hv, hl⟩, hr⟩ := h
    have hl := eq_of_beqWith heq hl
    have hr := eq_of_beqWith heq hr
    subst hl hr
    cases v <;> cases v'
    · rfl
    · simp at hv
    · simp at hv
    · rw [heq _ _ hv]

end Trie

namespace World

/-- The block is not air: what a cell of a world has to satisfy (`World.noAir`). -/
def notAir (b : Block) : Bool := !decide (b = .AIR)

/-- What a trie has to satisfy to be the cells of a world: no empty subtree, and no cell that
is stored as air. -/
def treeOk (t : Trie Block) : Bool := t.wfb && t.allValues notAir

/-- The world whose cells are the trie `t`. With `t` written out in constructors this is a
world the kernel reads without building it; the proof `h` is checked where the term is
defined and never looked at again. -/
def ofTree (t : Trie Block) (h : treeOk t = true) : World :=
  ⟨⟨t, Trie.wf_of_wfb (by simp only [treeOk, Bool.and_eq_true] at h; exact h.1)⟩,
    fun p hp => by
      simp only [treeOk, Bool.and_eq_true] at h
      have := Trie.of_allValues h.2 hp
      simp [notAir] at this⟩

/-- Comparison of two worlds, node by node of their tries. -/
def beq (a b : World) : Bool :=
  Trie.beqWith (fun x y => decide (x = y)) a.cells.tree b.cells.tree

theorem eq_of_beq (a b : World) (h : a.beq b = true) : a = b :=
  eq_of_cells_eq (PosMap.eq_of_tree_eq
    (Trie.eq_of_beqWith (fun _ _ h => of_decide_eq_true h) h))

end World

namespace Level

/-- Field by field comparison of two levels without entities: `true` when neither level has an
entity and every other field is the same. This is the comparison of a checkpoint lemma. Every
field is compared, also the random number generator and the counters that no block of the
circuit may ever read, so that nothing is left unevaluated from one tick to the next. -/
def beqBlocks (a b : Level) : Bool :=
  a.entities.isEmpty && b.entities.isEmpty &&
  decide (a.world = b.world) && decide (a.blockEntities = b.blockEntities) &&
  decide (a.blockEntityTickers = b.blockEntityTickers) &&
  decide (a.pendingBlockEntityTickers = b.pendingBlockEntityTickers) &&
  decide (a.tickingBlockEntities = b.tickingBlockEntities) &&
  decide (a.handlingTick = b.handlingTick) &&
  decide (a.tickedBlockEntities = b.tickedBlockEntities) &&
  decide (a.ticks = b.ticks) && decide (a.ticksToRun = b.ticksToRun) &&
  decide (a.subTickCount = b.subTickCount) && decide (a.blockEvents = b.blockEvents) &&
  decide (a.nextEntityIndex = b.nextEntityIndex) && decide (a.gameTime = b.gameTime) &&
  decide (a.random = b.random) && decide (a.lootSequences = b.lootSequences) &&
  decide (a.updateStack = b.updateStack) && decide (a.updatesAdded = b.updatesAdded) &&
  decide (a.updateCount = b.updateCount) && decide (a.overflow = b.overflow) &&
  decide (a.recentTorchToggles = b.recentTorchToggles) && decide (a.dayTime = b.dayTime) &&
  decide (a.advanceTime = b.advanceTime) && decide (a.weather = b.weather) &&
  decide (a.lightWorld = b.lightWorld) && decide (a.playerMenu = b.playerMenu) &&
  decide (a.fluidTicks = b.fluidTicks) && decide (a.fluidTicksToRun = b.fluidTicksToRun) &&
  decide (a.randValue = b.randValue) && decide (a.randomTickSpeed = b.randomTickSpeed) &&
  decide (a.blockDrops = b.blockDrops) && decide (a.randomTickBox = b.randomTickBox) &&
  decide (a.randomSourceCount = b.randomSourceCount) &&
  decide (a.fireSpreadRadiusAroundPlayer = b.fireSpreadRadiusAroundPlayer) &&
  decide (a.blockEntityTickerStates = b.blockEntityTickerStates)

/-- Soundness of the checkpoint comparison: two levels that `beqBlocks` accepts are equal.

The proof takes both levels apart into their fields. A field that is added to `Level` and not
to `beqBlocks` makes it fail, so the comparison cannot silently skip one. -/
theorem eq_of_beqBlocks {a b : Level} (h : a.beqBlocks b = true) : a = b := by
  cases a
  cases b
  simp only [beqBlocks, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, and_assoc] at h
  obtain ⟨rfl, rfl, h⟩ := h
  simp only [h]

/-- A level without entities is accepted against itself. -/
theorem beqBlocks_self {a : Level} (h : a.entities = []) : a.beqBlocks a = true := by
  simp [beqBlocks, h]

/-- The comparison answers `true` exactly for equal levels without entities. -/
theorem beqBlocks_iff {a b : Level} : a.beqBlocks b = true ↔ a = b ∧ a.entities = [] :=
  ⟨fun h => ⟨eq_of_beqBlocks h, by
      simp only [beqBlocks, Bool.and_eq_true, List.isEmpty_iff, and_assoc] at h
      exact h.1⟩,
    fun ⟨h, he⟩ => h ▸ beqBlocks_self he⟩

/-- The level `r` with the blocks `w`, and with `lw` for the blocks as the light engine last
saw them. This is the form of a checkpoint: `r` is the level without its two worlds. -/
def withWorlds (r : Level) (w lw : World) : Level := { r with world := w, lightWorld := lw }

/-- The comparison `beqBlocks` without the two worlds: `true` when neither level has an entity
and every field but `world` and `lightWorld` is the same. -/
def beqRest (a b : Level) : Bool :=
  a.entities.isEmpty && b.entities.isEmpty &&
  decide (a.blockEntities = b.blockEntities) &&
  decide (a.blockEntityTickers = b.blockEntityTickers) &&
  decide (a.pendingBlockEntityTickers = b.pendingBlockEntityTickers) &&
  decide (a.tickingBlockEntities = b.tickingBlockEntities) &&
  decide (a.handlingTick = b.handlingTick) &&
  decide (a.tickedBlockEntities = b.tickedBlockEntities) &&
  decide (a.ticks = b.ticks) && decide (a.ticksToRun = b.ticksToRun) &&
  decide (a.subTickCount = b.subTickCount) && decide (a.blockEvents = b.blockEvents) &&
  decide (a.nextEntityIndex = b.nextEntityIndex) && decide (a.gameTime = b.gameTime) &&
  decide (a.random = b.random) && decide (a.lootSequences = b.lootSequences) &&
  decide (a.updateStack = b.updateStack) && decide (a.updatesAdded = b.updatesAdded) &&
  decide (a.updateCount = b.updateCount) && decide (a.overflow = b.overflow) &&
  decide (a.recentTorchToggles = b.recentTorchToggles) && decide (a.dayTime = b.dayTime) &&
  decide (a.advanceTime = b.advanceTime) && decide (a.weather = b.weather) &&
  decide (a.playerMenu = b.playerMenu) &&
  decide (a.fluidTicks = b.fluidTicks) && decide (a.fluidTicksToRun = b.fluidTicksToRun) &&
  decide (a.randValue = b.randValue) && decide (a.randomTickSpeed = b.randomTickSpeed) &&
  decide (a.blockDrops = b.blockDrops) && decide (a.randomTickBox = b.randomTickBox) &&
  decide (a.randomSourceCount = b.randomSourceCount) &&
  decide (a.fireSpreadRadiusAroundPlayer = b.fireSpreadRadiusAroundPlayer) &&
  decide (a.blockEntityTickerStates = b.blockEntityTickerStates)

/-- Soundness of the comparison in parts: a level whose blocks are `w`, whose light engine saw
`lw`, and that `beqRest` accepts against `r`, is `r.withWorlds w lw`. As with
`eq_of_beqBlocks`, a field that is added to `Level` and to neither part makes the proof
fail. -/
theorem eq_withWorlds (a r : Level) (w lw : World) (hw : a.world = w) (hl : a.lightWorld = lw)
    (hr : a.beqRest r = true) : a = r.withWorlds w lw := by
  cases a
  cases r
  simp only [beqRest, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, and_assoc] at hr
  simp only at hw hl
  subst hw hl
  obtain ⟨rfl, rfl, hr⟩ := hr
  simp only [withWorlds, hr]

end Level

namespace Schedule

/-- The inputs that arrive before game tick `k + 1`; none past the end of the schedule. -/
def inputsAt (s : Schedule) (k : ℕ) : List Input := s.getD k []

/-- No input arrives before the game ticks `k + 1` to `k + m` of the schedule, and the schedule
has that many game ticks. -/
def idleBetween (s : Schedule) (k m : ℕ) : Bool :=
  decide (k + m ≤ s.length) && ((s.take (k + m)).drop k).all List.isEmpty

/-- The schedule `s` followed by the schedule `s'`. -/
def andThen (s s' : Schedule) : Schedule := s ++ s'

end Schedule

namespace Rules

variable (r : Rules)

@[simp]
theorem stepWith_nil (l : Level) : r.stepWith [] l = r.step l := rfl

@[simp]
theorem runSchedule_nil (l : Level) : r.runSchedule [] l = l := rfl

@[simp]
theorem runSchedule_cons (is : List Input) (s : Schedule) (l : Level) :
    r.runSchedule (is :: s) l = r.runSchedule s (r.stepWith is l) := by
  simp only [runSchedule, List.foldl_cons]

theorem runSchedule_append (s s' : Schedule) (l : Level) :
    r.runSchedule (s ++ s') l = r.runSchedule s' (r.runSchedule s l) :=
  List.foldl_append ..

/-- A schedule without inputs is as many game ticks. -/
theorem runSchedule_idle (n : ℕ) (l : Level) : r.runSchedule (.idle n) l = r.steps n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    change r.runSchedule ([] :: Schedule.idle n) l = _
    rw [steps, iterate_succ_apply, ← steps, ← ih, runSchedule_cons, stepWith_nil]

theorem steps_add (m n : ℕ) (l : Level) : r.steps (m + n) l = r.steps n (r.steps m l) := by
  rw [steps, steps, steps, Nat.add_comm, iterate_add_apply]

variable {r}

/-- Joining checkpoints: if the first `k` ticks of the schedule take `l` to `l'`, and tick
`k + 1` with its inputs takes `l'` to `l''`, then the first `k + 1` ticks take `l` to `l''`.

Applied to checkpoint names, the kernel checks this without looking into the levels. -/
theorem runSchedule_take_succ {s : Schedule} {k : ℕ} {l l' l'' : Level}
    (hk : r.runSchedule (s.take k) l = l') (hs : r.stepWith (s.inputsAt k) l' = l'')
    (hlt : k < s.length) : r.runSchedule (s.take (k + 1)) l = l'' := by
  rw [List.take_add_one, runSchedule_append, hk, List.getElem?_eq_getElem hlt]
  rw [Schedule.inputsAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hs
  exact hs

/-- A step lemma under other names: the game tick `k + 1` of the schedule `s` from the level
`l` is what it is for a schedule `s'` and a level `l'` that are equal to them. The command
`checkpoints` evaluates a game tick on the schedule and the level written out, and states
the lemma about the definitions the file gave. All arguments are explicit: the command writes
the term. -/
theorem stepWith_congr (r : Rules) (s s' : Schedule) (l l' m : Level) (k : ℕ) (hs : s = s')
    (hl : l = l') (h : r.stepWith (s'.inputsAt k) l' = m) : r.stepWith (s.inputsAt k) l = m := by
  subst hs hl
  exact h

/-- The first tick of a schedule, as the start of a chain of `runSchedule_take_succ`. -/
theorem runSchedule_take_one {s : Schedule} {l l' : Level}
    (hs : r.stepWith (s.inputsAt 0) l = l') (hlt : 0 < s.length) :
    r.runSchedule (s.take 1) l = l' :=
  runSchedule_take_succ (k := 0) rfl hs hlt

/-- The end of a chain: all the ticks of the schedule. -/
theorem runSchedule_of_take {s : Schedule} {n : ℕ} {l l' : Level}
    (h : r.runSchedule (s.take n) l = l') (hn : s.length = n) : r.runSchedule s l = l' := by
  rwa [List.take_of_length_le hn.le] at h

/-- From two checkpoints of one run to a statement about game ticks: if no input arrives
between game tick `k` and game tick `k + m` of the schedule, then `m` game ticks take the
level after `k` ticks to the level after `k + m` ticks. This is how a cycle certificate
(`Rules.Cycle`) is read off the checkpoints of a clock. -/
theorem steps_of_runs {s : Schedule} {k m : ℕ} {l l' l'' : Level}
    (hk : r.runSchedule (s.take k) l = l') (hkm : r.runSchedule (s.take (k + m)) l = l'')
    (hidle : s.idleBetween k m = true) : r.steps m l' = l'' := by
  simp only [Schedule.idleBetween, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.isEmpty_iff] at hidle
  obtain ⟨hlen, hall⟩ := hidle
  have h₁ : s.take (k + m) = s.take k ++ (s.take (k + m)).drop k := by
    have h := (List.take_append_drop k (s.take (k + m))).symm
    rwa [List.take_take, Nat.min_eq_left (Nat.le_add_right k m)] at h
  have h₂ : (s.take (k + m)).drop k = Schedule.idle m :=
    List.eq_replicate_iff.2 ⟨by rw [List.length_drop, List.length_take]; omega, hall⟩
  rw [h₁, runSchedule_append, hk, h₂, runSchedule_idle] at hkm
  exact hkm

/-- A run in two parts: the schedule `s` from `l`, then the schedule `s'` from where that
ended. -/
theorem runSchedule_andThen {s s' : Schedule} {l l' l'' : Level}
    (h : r.runSchedule s l = l') (h' : r.runSchedule s' l' = l'') :
    r.runSchedule (s.andThen s') l = l'' := by
  rw [Schedule.andThen, runSchedule_append, h, h']

end Rules

end Redstone
