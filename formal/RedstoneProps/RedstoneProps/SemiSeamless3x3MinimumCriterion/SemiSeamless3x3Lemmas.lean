import RedstoneProps.SemiSeamless3x3MinimumCriterion.SemiSeamless3x3
import RedstoneProps.Simple2x2DoorIsPistonDoor.PistonDoorLemmas

/-!
# Lemmas about regular semi-seamless 3×3 piston doors

The lemmas about the definitions of
`formal/RedstoneProps/RedstoneProps/SemiSeamless3x3MinimumCriterion/SemiSeamless3x3.lean`: what
follows from them. The definitions are there; this file states and proves facts about them.
-/

namespace Redstone.Spec.SemiSeamless3x3

/-- Lift a one-tick simulation on the supported fragment to an actual complete direct-input
run of the repository engine. The relation includes the complete Level needed for a following
input; every related step must stay within the engine's execution bounds. -/
theorem direct_run_of_simulation (g : Java26_3) (d : Layout) (face : Direction)
    (related : g.State → Level → Prop)
    (step : ∀ s l, related s l → ∀ press : Bool,
      let next := rules.stepWith (if press then [.use d.input face] else []) l
      next.overflow = false ∧ related (g.tick d .direct press g.ordinaryChoice s).after next)
    (n : ℕ) (s : g.State) (l : Level) (press : Bool) (h : related s l) :
    related (operate g d .direct s press (List.replicate n g.ordinaryChoice)).last
      (rules.runSchedule (directSchedule d face press n) l) := by
  induction n generalizing s l press with
  | zero => cases press <;> exact h
  | succ n ih =>
    have head : directSchedule d face press (n + 1) =
        (if press then [.use d.input face] else []) :: directSchedule d face false n := by
      cases press <;> rfl
    simp only [head, List.replicate_succ, operate, Rules.runSchedule_cons]
    exact ih (g.tick d .direct press g.ordinaryChoice s).after
      (rules.stepWith (if press then [.use d.input face] else []) l) false (step s l h press).2

assert_standard_axioms direct_run_of_simulation

end Redstone.Spec.SemiSeamless3x3
