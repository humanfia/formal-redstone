import RedstoneProps.ShiftInvariance.Basic
import RedstoneProps.ShiftInvariance.Torch
import RedstoneProps.ShiftInvariance.Diode
import RedstoneProps.ShiftInvariance.Dust
import RedstoneProps.ShiftInvariance.Simple
import RedstoneProps.ShiftInvariance.Piston

/-!
# A game tick commutes with the time shift: the rules of the game

The last step of the proof that `formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean` states,
for any kinds `K` (`ShiftInvariant.Kinds`: where the containers of the level are, and whether it may
have pistons): the behaviour that the rules of the game give every block that is no container has
reactions that commute with the shift (`behOK_rules`); if the containers of `K` are covered too
(`Covered K`), so has the environment at every nesting depth (`envOK_rules`), and a game tick, an
input and a run with inputs commute with the shift on the levels of the class `Joint K`
(`step_shiftR`, `commutes_input`, `commutes_runSchedule`).

`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean` is the case without containers
(`Kinds.none`, the class `Calm`);
`formal/RedstoneProps/RedstoneProps/ShiftInvarianceHoppersBesideRedstone.lean` is the case with
hoppers and containers next to redstone components that react.

The induction on the nesting depth has its base at depth zero, where every reaction is that
of `Behaviour.exhausted`: it sets `Level.overflow` and changes nothing else. A shape update
answers there with the block that is at the position, so that the blocks stay as they are and
every container keeps its cell (`hooksOK_exhausted`).
-/

namespace Redstone

namespace ShiftInvariant

open Level

open Stamped (kindOf beKind)

section Rules

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

/-- An allowed block without properties is the block of redstone or has the behaviour of
`BlockBehaviour` itself. -/
theorem behOK_plain {i : Blocks.Plain.Id} (h : plainOK i = true) :
    BehOK K m dt dc (rules.block (.plain i)) := by
  cases i <;> first
    | exact absurd h Bool.false_ne_true
    | exact behOK_inert rfl
    | exact behOK_poweredBlock rfl

/-- **Every allowed block has a behaviour whose reactions commute with the shift.** -/
theorem behOK_rules {b : Block} (h : allowed K b = true) : BehOK K m dt dc (rules.block b) := by
  cases b
  case plain i => exact behOK_plain h
  case rotatedPillar i s => exact behOK_inert h
  case glazedTerracotta i s => exact behOK_inert h
  case hay s => exact behOK_inert h
  case repeater s => exact behOK_repeater s
  case redstoneTorch s => exact behOK_torch (.floor s)
  case redstoneWallTorch s => exact behOK_torch (.wall s)
  case redstoneWire s => exact behOK_dust s
  case comparator s => exact behOK_comparator s
  case observer s => exact behOK_observer s
  case redstoneLamp s => exact behOK_lamp s
  case lever s => exact behOK_lever s
  case button i s => exact behOK_button i s
  case copperBulb i s =>
    exact behOK_bulb (mk := fun lit powered => .copperBulb i ⟨lit, powered⟩) (fun _ _ => rfl)
      s.lit s.powered
  case weatheringCopperBulb i s =>
    exact behOK_bulb (mk := fun lit powered => .weatheringCopperBulb i ⟨lit, powered⟩)
      (fun _ _ => rfl) s.lit s.powered
  case note s => exact behOK_note s
  case pistonBase i s =>
    haveI : Pistons K := ⟨h⟩
    exact behOK_pistonBase i s
  case pistonHead s =>
    haveI : Pistons K := ⟨h⟩
    exact behOK_pistonHead s
  case movingPiston s =>
    haveI : Pistons K := ⟨h⟩
    exact behOK_movingPiston s
  all_goals exact absurd h Bool.false_ne_true

/-- The same, in the form that `EnvOK` asks for. -/
theorem behOKAt_of_allowed {b : Block} (h : allowed K b = true) :
    BehOKAt K m dt dc (kindOf b) (rules.block b) := by
  rw [kindOf_of_allowed h]
  exact (behOK_rules h).toAt

/-- For a kind of container that the level has nowhere, nothing is asked of a behaviour. -/
theorem behOKAt_vacuous {k : BlockId} (hk : ∀ p, K.kind p ≠ some k) (b : Behaviour) :
    BehOKAt K m dt dc (some k) b where
  signal _ _ p _ hp := absurd hp.out.symm (hk p)
  directSignal _ _ p _ hp := absurd hp.out.symm (hk p)
  analogSignal _ _ p _ hp := absurd hp.out.symm (hk p)
  newBlockEntity h := nomatch h
  neighborChanged p _ _ hp := absurd hp.out.symm (hk p)
  onPlace p _ _ hp := absurd hp.out.symm (hk p)
  affectNeighborsAfterRemoval p _ hp := absurd hp.out.symm (hk p)
  updateShape p _ _ _ _ hp := absurd hp.out.symm (hk p)
  updateIndirectNeighbourShapes p _ _ hp := absurd hp.out.symm (hk p)
  tick p hp := absurd hp.out.symm (hk p)
  triggerEvent p _ _ hp := absurd hp.out.symm (hk p)
  preRemoveSideEffects h := nomatch h
  blockEntityTick p hp := absurd hp.out.symm (hk p)
  useWithoutItem h := nomatch h

/-- The rules of the game give every block of the class a behaviour whose reactions commute
with the shift: the allowed blocks (`behOK_rules`), and the containers that `K` has. -/
class Covered (K : Kinds) : Prop where
  behOK : ∀ (m : Bool) (dt dc : ℕ) (b : Block), Good K b →
    BehOKAt K m dt dc (kindOf b) (rules.block b)

/-- Without containers there is nothing to add to `behOK_rules`. -/
instance Covered.none : Covered Kinds.none where
  behOK m dt dc b hb := by
    cases hk : kindOf b with
    | none => exact hk ▸ behOKAt_of_allowed (hb.ok hk)
    | some k => exact behOKAt_vacuous (fun _ h => by cases h) _

/-- **The environment of the rules, at any nesting depth, is good.** -/
theorem envOK_rules [Covered K] (depth : ℕ) : EnvOK K m dt dc (rules.env depth) := by
  induction depth with
  | zero =>
    exact ⟨fun b hb => hooksOK_exhausted (Covered.behOK m dt dc b hb),
      fun _ _ _ _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩⟩
  | succ depth ih =>
    refine ⟨fun b hb => ?_, fun n p c => onGameEvent_inv n p c _ ih⟩
    change HooksOK K m dt dc (kindOf b)
      (b.pinned fun b => (rules.block b).close (rules.env depth))
    rw [Block.pinned_eq]
    exact hooksOK_close (Covered.behOK m dt dc b hb) ih

end Rules

/-! ### The game tick -/

section Main

variable {K : Kinds} [Covered K] {dt dc : ℕ}

attribute [local irreducible] Level.tick Rules.env maxDepth

/-- A game tick, as the state transformer the lemmas are about. -/
theorem step_eq (l : Level) :
    rules.step l = (run (Level.tick.run (rules.env maxDepth)) l).2 := rfl

/-- **A game tick commutes with the time shift on the levels of the class, and keeps them in
it**, in either mode: with `m = false` and `g` the generator of `l`, the generator afterwards
is that of `rules.step l`; with `m = true`, `g` is any state. -/
theorem step_shiftR {m : Bool} {l : Level} (hl : Joint K l) (g : JavaRandom)
    (hg : m = false → g = l.random) :
    (∃ g', (m = false → g' = (rules.step l).random) ∧
      rules.step (l.shiftR dt dc g) = (rules.step l).shiftR dt dc g') ∧
      Joint K (rules.step l) := by
  rw [step_eq, step_eq]
  exact (tick_inv (rules.env maxDepth) (envOK_rules maxDepth) l g hl hg).2

/-- A game tick of a level of the class gives a level of the class. -/
theorem joint_step {l : Level} (hl : Joint K l) : Joint K (rules.step l) :=
  (step_shiftR (m := false) (dt := 0) (dc := 0) hl l.random fun _ => rfl).2

/-- Any number of game ticks of a level of the class gives a level of the class. -/
theorem joint_steps {l : Level} (hl : Joint K l) (n : ℕ) : Joint K (rules.steps n l) := by
  induction n with
  | zero => exact hl
  | succ n ih =>
    rw [Rules.steps_add]
    exact joint_step ih

end Main

/-! ### Runs with inputs

A circuit that is driven from outside (a lever that is switched, a button that is pressed) is
not a clock: it repeats because its input does. The same commutation holds for a whole run
with inputs, as long as the inputs are ones the lemmas cover (`inputOK`: a block that is no
container is used with an empty hand, an allowed block is set where there is no container, a
block that is no container is destroyed). -/

section Inputs

attribute [local irreducible] Rules.env maxDepth

/-- `f` commutes with the shift on the levels of the class and keeps them in it, in the mode
`m`. -/
def CommutesK (K : Kinds) (m : Bool) (dt dc : ℕ) (f : Level → Level) : Prop :=
  ∀ l g, Joint K l → (m = false → g = l.random) →
    (∃ g', (m = false → g' = (f l).random) ∧ f (l.shiftR dt dc g) = (f l).shiftR dt dc g') ∧
      Joint K (f l)

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

theorem CommutesK.comp {f f' : Level → Level} (hf : CommutesK K m dt dc f)
    (hf' : CommutesK K m dt dc f') : CommutesK K m dt dc fun l => f' (f l) := by
  intro l g hl hg
  obtain ⟨⟨g₁, hg₁, h₁⟩, hc₁⟩ := hf l g hl hg
  obtain ⟨⟨g₂, hg₂, h₂⟩, hc₂⟩ := hf' (f l) g₁ hc₁ hg₁
  exact ⟨⟨g₂, hg₂, (congrArg f' h₁).trans h₂⟩, hc₂⟩

theorem CommutesK.foldl {α : Type} {f : Level → α → Level} {xs : List α}
    (h : ∀ x ∈ xs, CommutesK K m dt dc fun l => f l x) :
    CommutesK K m dt dc fun l => xs.foldl f l := by
  induction xs with
  | nil => exact fun l g hl hg => ⟨⟨g, hg, rfl⟩, hl⟩
  | cons x xs ih =>
    exact CommutesK.comp (h x (List.mem_cons_self ..)) (ih fun y hy =>
      h y (List.mem_cons_of_mem _ hy))

variable [Covered K]

theorem commutesK_step : CommutesK K m dt dc rules.step := fun _ g hl hg => step_shiftR hl g hg

/-- An input, as the state transformer the lemmas are about. -/
theorem input_eq (i : Input) (l : Level) :
    rules.input i l = (run (i.apply.run (rules.env maxDepth)) l).2 := rfl

theorem commutesK_input {i : Input} (hi : inputOK K i = true) :
    CommutesK K m dt dc (rules.input i) := by
  intro l g hl hg
  rw [input_eq, input_eq]
  exact (apply_inv hi (rules.env maxDepth) (envOK_rules maxDepth) l g hl hg).2

/-- Every input of the schedule is one the lemmas cover. -/
def scheduleOKK (K : Kinds) (s : Schedule) : Bool := s.all fun is => is.all (inputOK K)

theorem scheduleOKK_append {s t : Schedule} (hs : scheduleOKK K s = true)
    (ht : scheduleOKK K t = true) : scheduleOKK K (s ++ t) = true := by
  unfold scheduleOKK at hs ht ⊢
  rw [List.all_append, hs, ht]
  rfl

theorem scheduleOKK_repeat {s : Schedule} (hs : scheduleOKK K s = true) (k : ℕ) :
    scheduleOKK K (List.replicate k s).flatten = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact scheduleOKK_append hs ih

theorem scheduleOKK_take {s : Schedule} (hs : scheduleOKK K s = true) (j : ℕ) :
    scheduleOKK K (s.take j) = true := by
  unfold scheduleOKK at hs ⊢
  rw [List.all_eq_true] at hs ⊢
  exact fun is his => hs is (List.mem_of_mem_take his)

theorem commutesK_stepWith {is : List Input} (h : is.all (inputOK K) = true) :
    CommutesK K m dt dc (rules.stepWith is) :=
  CommutesK.comp (f := fun l => is.foldl (fun l i => rules.input i l) l)
    (CommutesK.foldl fun i hi => commutesK_input (List.all_eq_true.1 h i hi)) commutesK_step

/-- **A run with inputs commutes with the time shift on the levels of the class**, in either
mode. -/
theorem commutesK_runSchedule {s : Schedule} (hs : scheduleOKK K s = true) :
    CommutesK K m dt dc (rules.runSchedule s) :=
  CommutesK.foldl fun is his => commutesK_stepWith (List.all_eq_true.1 hs is his)

end Inputs

/-! ### Deciding the class -/

/-- Every value of the trie satisfies `P`. -/
def trieAll {α : Type} (P : α → Bool) : Trie α → Bool
  | .leaf => true
  | .node l v r => trieAll P l && v.all P && trieAll P r

theorem trieAll_get {α : Type} {P : α → Bool} :
    ∀ {t : Trie α}, trieAll P t = true → ∀ {k : ℕ} {v : α}, t.get k = some v → P v = true
  | .leaf, _, _, _, h => nomatch h
  | .node l w r, ht, k, v, h => by
    simp only [trieAll, Bool.and_eq_true] at ht
    obtain ⟨⟨hl, hw⟩, hr⟩ := ht
    cases k with
    | zero =>
      have e : w = some v := h
      rw [e] at hw
      exact hw
    | succ k =>
      have e : (if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)) = some v := h
      split at e
      · exact trieAll_get hl e
      · exact trieAll_get hr e

end ShiftInvariant

assert_standard_axioms ShiftInvariant.behOK_rules
assert_standard_axioms ShiftInvariant.envOK_rules
assert_standard_axioms ShiftInvariant.step_shiftR
assert_standard_axioms ShiftInvariant.commutesK_runSchedule

end Redstone
