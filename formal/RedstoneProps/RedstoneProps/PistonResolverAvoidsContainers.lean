import RedstoneProps.SlimeSticksToAllButHoney
import RedstoneProps.ShiftInvariance.Basic

/-!
# What the structure resolver of a piston lists, next to containers

`PistonBaseBlock.moveBlocks` (`Component.Piston.moveBlocks`) writes blocks to positions that
the structure resolver computes (`PistonMotion.resolve`): it breaks the blocks of `toDestroy`,
puts a moving block one step further along the push for every block of `toPush`, clears the
cells that are left empty, and, when the piston extends, puts the moving head in the cell in
front of it. The classes of levels on which a game tick commutes with the time shift protect
the cells of the containers by asking, of everything that writes a block, that the position
holds no container (`ShiftInvariant.At K none p`). This file proves that statement for the
resolver, on every level in which no block is slime or honey, for a piston that extends and
for a piston that retracts.

## The closure of the resolver (`resolve_closed`)

Let the resolver answer that the piston can move. Then

* every position of `toPush` holds a block that is not air and that can be pushed along the
  push (`isPushable` with the flag that accepts blocks that break);
* every position of `toDestroy` holds a block that pistons break (`PushReaction.popped`);
* **every pushed block lands in a listed position or in air**: one step along the push from a
  position of `toPush` is a position of `toPush`, a position of `toDestroy`, or an empty cell;
* when the piston extends, the cell in front of it (where the head goes) is a position of
  `toPush`, a position of `toDestroy`, or an empty cell.

All this is about the level the resolver reads: `moveBlocks` calls the resolver after it has
cleared the head of a retracting piston and before it writes anything else. That the writes
which follow keep the class is not proved here.

## Containers are never moved (`resolve_containerFree`)

A hopper, a chest, a barrel, a dropper and a dispenser have a block entity and react to
pistons as ordinary blocks, so `isPushable` refuses them from every side
(`isPushable_of_kindOf`), and pistons do not break them. With the closure, no position that
`moveBlocks` breaks, fills with a moving block or clears holds a container, and neither does
the cell of the head. The levels of the classes `Calm`, `Depot` and `Joint` have no slime and
no honey (`noSticky_of_joint`), so this holds on all of them.

## What is left out, and why the class `Joint` still has no pistons

* **Slime and honey.** With sticky blocks the resolver starts lines sideways
  (`addBranchingBlocks`) that reorder `toPush` when they meet; the closure is not proved for
  them. No level of the classes has such a block.
* **The retraction of a piston that faces a container.** The resolver is not the only place
  where a piston writes to a position it computes: a piston that retracts removes the block in
  front of it (`level.removeBlock(pos.relative(direction), false)` in
  `PistonBaseBlock.triggerEvent`) without asking the resolver, whatever that block is. The
  piston that receives the event is the one at the position of the event *when the event is
  run*, with the facing of that moment. An extended piston faces no container (it extended
  into its cell), but a retracted piston may: one that another piston pushed until it faces a
  hopper, for instance. If a block event to retract, queued for a piston that stood there
  earlier in the same game tick and has since been destroyed (its head removed by a third
  piston), is run on such a piston, the game removes the hopper. A class of levels closed under
  game ticks therefore has to say which pistons may face containers and which block events may
  wait at which positions: a statement about the piston at a position *and* the queue of block
  events together. The classes of `formal/RedstoneProps/RedstoneProps/ShiftInvariance` describe a
  level position by position (`Is`, `BEat`), and the block events not at all, so this is not
  expressible in them without changing the framework (`Kinds`, `Is`, `BEat`, `Joint` and the hook
  for block events of `HooksOK`). The same holds for the facing of a retracting piston, which the
  game takes from the data of the block event (`from3DDataValue (b1 % 8)`), not from the piston.
-/

-- The case splits over the states of the blocks try several closing tactics, not all of which
-- are needed for every state.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Redstone

namespace PistonMotion

/-- One more step along a line is one step from its last cell. -/
theorem relative_succ' (p : Pos) (d : Direction) (n : ℕ) :
    relative p d (n + 1) = (relative p d n).step d := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih (p.step d)

/-- The cell two in front of a piston is not the piston. -/
theorem relative_two_ne (p : Pos) (d : Direction) : relative p d 2 ≠ p := by
  intro h
  have h' := congrArg (along d) h
  rw [along_relative] at h'
  omega

/-- The cell in front of a piston is not the piston. -/
theorem step_ne (p : Pos) (d : Direction) : p.step d ≠ p := by
  intro h
  have h' := congrArg (along d) h
  rw [along_step] at h'
  omega

/-- What `isPushable` answers does not depend on the direction from which a block that is
not "push only" was reached, and for such a block it is yes when reached along the push. -/
theorem isPushable_self_of {state : Block} {pos : Pos} {d c : Direction} {a : Bool}
    (h : isPushable state pos d a c = true) : isPushable state pos d a d = true := by
  unfold isPushable at h ⊢
  repeat' split at h
  all_goals try cases h
  all_goals repeat' split
  all_goals first | rfl | assumption | simp_all

/-- **A block with a block entity that pistons neither break nor only push is never moved**,
from any side. -/
theorem isPushable_of_hasBlockEntity {state : Block} (hair : state.isAir = false)
    (hbase : ∀ id s, state ≠ .pistonBase id s) (hbe : state.hasBlockEntity = true)
    (hpop : state.attrs.push ≠ .popped) (hpush : state.attrs.push ≠ .push)
    (pos : Pos) (d : Direction) (a : Bool) (c : Direction) :
    isPushable state pos d a c = false := by
  unfold isPushable
  repeat' split
  all_goals first
    | rfl
    | simp_all
    | exact absurd rfl (hbase _ _)

/-- A container reacts to pistons as an ordinary block. -/
theorem push_eq_of_kindOf {b : Block} {k : BlockId}
    (hk : ShiftInvariant.Stamped.kindOf b = some k) : b.attrs.push = .push_pull := by
  cases b with
  | hopper s => rcases s with ⟨_ | _, _ | _ | _ | _ | _⟩ <;> rfl
  | chest s => rcases s with ⟨_ | _ | _ | _, _ | _ | _, _ | _⟩ <;> rfl
  | barrel s => rfl
  | dropper s => rfl
  | dispenser s => rfl
  | _ => cases hk

/-- Pistons do not break containers. -/
theorem push_of_kindOf {b : Block} {k : BlockId} (hk : ShiftInvariant.Stamped.kindOf b = some k) :
    b.attrs.push ≠ .popped := by
  rw [push_eq_of_kindOf hk]
  decide

/-- **A container is never moved by a piston**: a hopper, a chest, a barrel, a dropper and a
dispenser are not air, have a block entity, and react to pistons as ordinary blocks. -/
theorem isPushable_of_kindOf {b : Block} {k : BlockId}
    (hk : ShiftInvariant.Stamped.kindOf b = some k) (pos : Pos) (d : Direction) (a : Bool)
    (c : Direction) : isPushable b pos d a c = false := by
  have hair : b.isAir = false := by
    cases h : b.isAir
    · rfl
    · rw [ShiftInvariant.kindOf_of_isAir h] at hk
      cases hk
  have hbe : b.hasBlockEntity = true := ShiftInvariant.hasBlockEntity_of_kindOf hk
  have hbase : ∀ id s, b ≠ .pistonBase id s := by
    rintro id s rfl
    cases hk
  have hpush := push_eq_of_kindOf hk
  exact isPushable_of_hasBlockEntity hair hbase hbe (by rw [hpush]; decide)
    (by rw [hpush]; decide) pos d a c

namespace ResolverCtx

variable (c : ResolverCtx)

/-- No block of the level the resolver reads is slime or honey. -/
def NoSticky : Prop := ∀ q, isSticky (c.level.blockAt q) = false

/-- The cell `x` is covered by the lists: it will be filled by a moved block, it is broken, or
it is empty. -/
def Cov (r : Resolver) (x : Pos) : Prop :=
  x ∈ r.toPush ∨ x ∈ r.toDestroy ∨ (c.level.blockAt x).isAir = true

/-- The block at `q` is one the resolver may list to be pushed: not air, and pushable along the
push. -/
def PushOK (q : Pos) : Prop :=
  (c.level.blockAt q).isAir = false ∧
    isPushable (c.level.blockAt q) q c.pushDirection true c.pushDirection = true

/-- **The closure of the lists**: every block to push can be pushed and lands in a covered
cell, every block to destroy is one that pistons break. -/
def Closed (r : Resolver) : Prop :=
  (∀ q ∈ r.toPush, c.PushOK q ∧ c.Cov r (q.step c.pushDirection)) ∧
    ∀ q ∈ r.toDestroy, (c.level.blockAt q).attrs.push = .popped

/-- Without slime or honey, the loop of `addBlockLine` that branches from sticky blocks does
nothing. -/
theorem branchUpTo_noSticky (hs : c.NoSticky) (line : Pos → Direction → StateM Resolver Bool)
    (last : ℕ) : ∀ fuel j (r : Resolver), c.branchUpTo line last fuel j r = (true, r)
  | 0, _, _ => rfl
  | fuel + 1, j, r => by
    rw [branchUpTo]
    by_cases hj : j > last
    · rw [ShiftInvariant.ite_pos hj]
      rfl
    · rw [ShiftInvariant.ite_neg hj, bind_apply, get_apply]
      dsimp only
      cases hi : r.toPush[j]? with
      | none => rfl
      | some pos =>
        dsimp only
        rw [ShiftInvariant.ite_neg (by simp [hs pos])]
        exact branchUpTo_noSticky hs line last fuel (j + 1) r

/-- Without slime or honey, the loop of `resolve` over `toPush` leaves both lists as they
are. -/
theorem resolveBranches_lists (hs : c.NoSticky) :
    ∀ fuel i (r : Resolver), (c.resolveBranches fuel i r).2.toPush = r.toPush ∧
      (c.resolveBranches fuel i r).2.toDestroy = r.toDestroy
  | 0, _, _ => ⟨rfl, rfl⟩
  | fuel + 1, i, r => by
    rw [resolveBranches, bind_apply, get_apply]
    dsimp only
    cases hi : r.toPush[i]? with
    | none => exact ⟨rfl, rfl⟩
    | some pos =>
      dsimp only
      rw [ShiftInvariant.ite_neg (by simp [hs pos])]
      exact resolveBranches_lists hs fuel (i + 1) r

/-- Reordering `toPush` at a collision keeps its cells. -/
theorem mem_reorder (b cp : ℕ) (r : Resolver) (x : Pos) :
    x ∈ (reorderListAtCollision b cp r).2.toPush ↔ x ∈ r.toPush := by
  change x ∈ r.toPush.take cp ++ r.toPush.drop (r.toPush.length - b) ++
      (r.toPush.take (r.toPush.length - b)).drop cp ↔ x ∈ r.toPush
  constructor
  · intro hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_of_mem_take hx
      · exact List.mem_of_mem_drop hx
    · exact List.mem_of_mem_take (List.mem_of_mem_drop hx)
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    by_cases h1 : i < cp
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩))
    · by_cases h2 : r.toPush.length - b ≤ i
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_iff_getElem.2 ⟨i - (r.toPush.length - b), by simp; omega, ?_⟩
        simp only [List.getElem_drop]
        congr 1
        omega
      · refine List.mem_append_right _ ?_
        refine List.mem_iff_getElem.2 ⟨i - cp, by simp; omega, ?_⟩
        simp only [List.getElem_drop, List.getElem_take]
        congr 1
        omega

theorem toDestroy_reorder (b cp : ℕ) (r : Resolver) :
    (reorderListAtCollision b cp r).2.toDestroy = r.toDestroy := rfl

/-- **The walk forward of a line, without slime or honey.** The line starts at `start`;
`toPush` holds cells of the line before the `i`-th, all of them, each pushable, and nothing is
to be destroyed yet. If the walk succeeds, the lists are closed, and they still hold every cell
of the line before the `i`-th. -/
theorem walkForward_closed (hs : c.NoSticky) (line : Pos → Direction → StateM Resolver Bool)
    (start : Pos) :
    ∀ fuel b i (r : Resolver),
      (∀ q ∈ r.toPush, c.PushOK q ∧ ∃ j < i, q = relative start c.pushDirection j) →
      (∀ j < i, relative start c.pushDirection j ∈ r.toPush) → r.toDestroy = [] →
      ∀ r', c.walkForward line start fuel b i r = (true, r') →
        c.Closed r' ∧ ∀ j < i, relative start c.pushDirection j ∈ r'.toPush
  | 0, _, _, _, _, _, _, _, h => absurd (congrArg Prod.fst h) Bool.false_ne_true
  | fuel + 1, b, i, r, hP, hM, hD, r', h => by
    have hcover : ∀ (r₁ : Resolver), (∀ x, x ∈ r₁.toPush ↔ x ∈ r.toPush) →
        c.Cov r₁ (relative start c.pushDirection i) →
        ∀ q ∈ r₁.toPush, c.Cov r₁ (q.step c.pushDirection) := by
      intro r₁ hr₁ hlast q hq
      obtain ⟨-, j, hj, rfl⟩ := hP q ((hr₁ q).1 hq)
      rw [← relative_succ']
      rcases Nat.lt_or_ge (j + 1) i with hlt | hge
      · exact Or.inl ((hr₁ _).2 (hM (j + 1) hlt))
      · have : j + 1 = i := by omega
        rw [this]
        exact hlast
    rw [walkForward, bind_apply, get_apply] at h
    dsimp only at h
    by_cases hcol : r.toPush.idxOf (relative start c.pushDirection i) < r.toPush.length
    · -- a collision: the last cell walked into is already listed
      rw [ShiftInvariant.ite_pos hcol, bind_apply] at h
      try dsimp only at h
      rw [branchUpTo_noSticky c hs] at h
      cases h
      have hmem := mem_reorder b (r.toPush.idxOf (relative start c.pushDirection i)) r
      refine ⟨⟨fun q hq => ⟨(hP q ((hmem q).1 hq)).1, ?_⟩, ?_⟩,
        fun j hj => (hmem _).2 (hM j hj)⟩
      · refine hcover _ hmem (Or.inl ((hmem _).2 ?_)) q hq
        exact List.idxOf_lt_length_iff.1 hcol
      · intro q hq
        rw [toDestroy_reorder, hD] at hq
        cases hq
    · rw [ShiftInvariant.ite_neg hcol] at h
      try dsimp only at h
      by_cases hair : (c.level.blockAt (relative start c.pushDirection i)).isAir = true
      · -- an empty cell ends the line
        rw [ShiftInvariant.ite_pos hair] at h
        cases h
        refine ⟨⟨fun q hq => ⟨(hP q hq).1, ?_⟩, ?_⟩, hM⟩
        · exact hcover r (fun _ => Iff.rfl) (Or.inr (Or.inr hair)) q hq
        · intro q hq
          rw [hD] at hq
          cases hq
      · rw [ShiftInvariant.ite_neg hair] at h
        by_cases hstop : (!isPushable (c.level.blockAt (relative start c.pushDirection i))
            (relative start c.pushDirection i) c.pushDirection true c.pushDirection ||
            decide (relative start c.pushDirection i = c.pistonPos)) = true
        · rw [ShiftInvariant.ite_pos hstop] at h
          exact absurd (congrArg Prod.fst h) Bool.false_ne_true
        · rw [ShiftInvariant.ite_neg hstop] at h
          have hpush : isPushable (c.level.blockAt (relative start c.pushDirection i))
              (relative start c.pushDirection i) c.pushDirection true c.pushDirection = true := by
            cases hP' : isPushable (c.level.blockAt (relative start c.pushDirection i))
                (relative start c.pushDirection i) c.pushDirection true c.pushDirection with
            | true => rfl
            | false => exact absurd (by simp [hP']) hstop
          by_cases hpop : (c.level.blockAt (relative start c.pushDirection i)).attrs.push =
              .popped
          · -- a block that pistons break ends the line
            rw [ShiftInvariant.ite_pos hpop, bind_apply] at h
            cases h
            refine ⟨⟨fun q hq => ⟨(hP q hq).1, ?_⟩, ?_⟩, hM⟩
            · exact hcover { r with toDestroy := r.toDestroy ++ [relative start c.pushDirection i] }
                (fun _ => Iff.rfl) (Or.inr (Or.inl (List.mem_append_right _ (List.mem_singleton_self _)))) q hq
            · intro q hq
              change q ∈ r.toDestroy ++ [relative start c.pushDirection i] at hq
              rw [hD] at hq
              rw [List.mem_singleton.1 hq]
              exact hpop
          · rw [ShiftInvariant.ite_neg hpop] at h
            by_cases hlen : r.toPush.length ≥ maxPushDepth
            · rw [ShiftInvariant.ite_pos hlen] at h
              exact absurd (congrArg Prod.fst h) Bool.false_ne_true
            · rw [ShiftInvariant.ite_neg hlen, bind_apply] at h
              -- the block is listed and the walk goes on
              have hok : c.PushOK (relative start c.pushDirection i) :=
                ⟨by simpa using hair, hpush⟩
              refine (walkForward_closed hs line start fuel (b + 1) (i + 1)
                { r with toPush := r.toPush ++ [relative start c.pushDirection i] } ?_ ?_ hD r'
                h).imp id fun h' j hj => h' j (by omega)
              · intro q hq
                change q ∈ r.toPush ++ [relative start c.pushDirection i] at hq
                rcases List.mem_append.1 hq with hq | hq
                · obtain ⟨hq₁, j, hj, e⟩ := hP q hq
                  exact ⟨hq₁, j, by omega, e⟩
                · rw [List.mem_singleton.1 hq]
                  exact ⟨hok, i, by omega, rfl⟩
              · intro j hj
                change _ ∈ r.toPush ++ [relative start c.pushDirection i]
                rcases Nat.lt_or_ge j i with hlt | hge
                · exact List.mem_append_left _ (hM j hlt)
                · have : j = i := by omega
                  rw [this]
                  exact List.mem_append_right _ (List.mem_singleton_self _)

end ResolverCtx

/-- **The closure of the structure resolver.** On a level in which no block is slime or honey,
if the resolver answers that the piston at `pistonPos` facing `direction` can extend
(`extending`) or retract, then: every block to push is not air and can be pushed, and one step
along the push from it is a cell that is listed or empty; every block to destroy is one that
pistons break; and if the piston extends, the cell in front of it is listed or empty. -/
theorem resolve_closed (level : Level) (pistonPos : Pos) (direction : Direction)
    (extending : Bool) (hs : ∀ q, isSticky (level.blockAt q) = false) (pd : Direction)
    (hpd : pd = if extending then direction else direction.opposite) (r : Resolver)
    (h : resolve level pistonPos direction extending = (true, r)) :
    ResolverCtx.Closed ⟨level, pistonPos, pd⟩ r ∧
      (extending = true →
        ResolverCtx.Cov ⟨level, pistonPos, pd⟩ r (pistonPos.step direction)) := by
  unfold resolve at h
  dsimp only at h
  -- the first block, where the line starts
  have hstart : (if extending then pistonPos.step direction else relative pistonPos direction 2)
      ≠ pistonPos := by
    cases extending
    · exact relative_two_ne _ _
    · exact step_ne _ _
  have hfront : extending = true →
      (if extending then pistonPos.step direction else relative pistonPos direction 2) =
        pistonPos.step direction := by
    intro he
    rw [ShiftInvariant.ite_pos he]
  generalize (if extending then pistonPos.step direction else relative pistonPos direction 2)
    = start at h hstart hfront
  rw [← hpd] at h
  have hs'' : ResolverCtx.NoSticky ⟨level, pistonPos, pd⟩ := hs
  by_cases hp : (!isPushable (level.blockAt start) start pd false direction) = true
  · rw [ShiftInvariant.ite_pos hp] at h
    by_cases hd : (extending && decide ((level.blockAt start).attrs.push = .popped)) = true
    · rw [ShiftInvariant.ite_pos hd] at h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      refine ⟨⟨fun q hq => (nomatch hq), fun q hq => ?_⟩, fun _ => ?_⟩
      · rw [List.mem_singleton.1 hq]
        exact hd.2
      · rw [← hfront hd.1]
        exact Or.inr (Or.inl (List.mem_singleton_self _))
    · rw [ShiftInvariant.ite_neg hd] at h
      exact absurd (congrArg Prod.fst h) Bool.false_ne_true
  · rw [ShiftInvariant.ite_neg hp] at h
    have hpush : isPushable (level.blockAt start) start pd false direction = true := by
      simpa using hp
    change (ResolverCtx.addBlockLine ⟨level, pistonPos, pd⟩ ResolverCtx.resolveFuel start pd >>=
      fun ok => if !ok then pure false else
        ResolverCtx.resolveBranches ⟨level, pistonPos, pd⟩ (maxPushDepth + 2) 0) {} =
          (true, r) at h
    rw [ResolverCtx.bind_apply] at h
    generalize hadd : ResolverCtx.addBlockLine ⟨level, pistonPos, pd⟩ ResolverCtx.resolveFuel
      start pd {} = res at h
    obtain ⟨ok, r₁⟩ := res
    cases ok
    · exact absurd (congrArg Prod.fst h) Bool.false_ne_true
    dsimp only at h
    have hlists := ResolverCtx.resolveBranches_lists ⟨level, pistonPos, pd⟩ hs''
      (maxPushDepth + 2) 0 r₁
    have hr : r.toPush = r₁.toPush ∧ r.toDestroy = r₁.toDestroy := by
      have e : (ResolverCtx.resolveBranches ⟨level, pistonPos, pd⟩ (maxPushDepth + 2) 0
          r₁).2 = r := congrArg Prod.snd h
      rw [← e]
      exact hlists
    -- what `addBlockLine` did with the first block
    have key : ResolverCtx.Closed ⟨level, pistonPos, pd⟩ r₁ ∧
        ((level.blockAt start).isAir = false → start ∈ r₁.toPush) := by
      rw [show ResolverCtx.resolveFuel = maxPushDepth + 3 + 1 from rfl,
        ResolverCtx.addBlockLine] at hadd
      dsimp only at hadd
      by_cases hair : (level.blockAt start).isAir = true
      · rw [ShiftInvariant.ite_pos hair] at hadd
        cases hadd
        exact ⟨⟨fun q hq => (nomatch hq), fun q hq => (nomatch hq)⟩,
          fun h' => absurd hair (by rw [h']; decide)⟩
      · rw [ShiftInvariant.ite_neg hair] at hadd
        have hpush' : isPushable (level.blockAt start) start pd false pd = true :=
          isPushable_self_of hpush
        rw [ShiftInvariant.ite_neg (by simp [hpush']), ShiftInvariant.ite_neg hstart,
          ResolverCtx.bind_apply, ResolverCtx.get_apply] at hadd
        dsimp only at hadd
        rw [ShiftInvariant.ite_neg (by simp), ShiftInvariant.ite_neg (by decide)] at hadd
        have hcb : ∀ n, ResolverCtx.countBehind ⟨level, pistonPos, pd⟩ start n
            (maxPushDepth + 1) (level.blockAt start) 1 = some 1 := by
          intro n
          rw [show maxPushDepth + 1 = 12 + 1 from rfl, ResolverCtx.countBehind]
          simp [hs start]
        rw [hcb] at hadd
        dsimp only at hadd
        rw [ResolverCtx.bind_apply] at hadd
        have hw := ResolverCtx.walkForward_closed ⟨level, pistonPos, pd⟩ hs''
          (ResolverCtx.addBlockLine ⟨level, pistonPos, pd⟩ (maxPushDepth + 3)) start
          (maxPushDepth + 2) 1 1 { toPush := [start] }
          (fun q hq => by
            rw [List.mem_singleton.1 hq]
            exact ⟨⟨by simpa using hair, isPushable_true_of_false hpush'⟩, 0, by omega,
              rfl⟩)
          (fun j hj => by
            have : j = 0 := by omega
            rw [this]
            exact List.mem_singleton_self _)
          rfl r₁ hadd
        exact ⟨hw.1, fun _ => hw.2 0 (by omega)⟩
    refine ⟨⟨fun q hq => ?_, fun q hq => ?_⟩, fun he => ?_⟩
    · rw [hr.1] at hq
      obtain ⟨h₁, h₂⟩ := key.1.1 q hq
      refine ⟨h₁, ?_⟩
      rcases h₂ with h₂ | h₂ | h₂
      · exact Or.inl (hr.1 ▸ h₂)
      · exact Or.inr (Or.inl (hr.2 ▸ h₂))
      · exact Or.inr (Or.inr h₂)
    · rw [hr.2] at hq
      exact key.1.2 q hq
    · rw [← hfront he]
      by_cases hair : (level.blockAt start).isAir = true
      · exact Or.inr (Or.inr hair)
      · exact Or.inl (hr.1 ▸ key.2 (by simpa using hair))

/-- **No container is ever moved, broken or overwritten by the resolver's lists.** On a level
in which no block is slime or honey, if the piston can move, then no position that
`moveBlocks` breaks (`toDestroy`), fills with a moving block (one step along the push from a
position of `toPush`), clears (a position of `toPush`), or, when the piston extends, gives to
the moving head, holds a hopper, a chest, a barrel, a dropper or a dispenser. -/
theorem resolve_containerFree (level : Level) (pistonPos : Pos) (direction : Direction)
    (extending : Bool) (hs : ∀ q, isSticky (level.blockAt q) = false) (pd : Direction)
    (hpd : pd = if extending then direction else direction.opposite) (r : Resolver)
    (h : resolve level pistonPos direction extending = (true, r)) :
    (∀ q ∈ r.toPush, ShiftInvariant.Stamped.kindOf (level.blockAt q) = none ∧
        ShiftInvariant.Stamped.kindOf (level.blockAt (q.step pd)) = none) ∧
      (∀ q ∈ r.toDestroy, ShiftInvariant.Stamped.kindOf (level.blockAt q) = none) ∧
      (extending = true →
        ShiftInvariant.Stamped.kindOf (level.blockAt (pistonPos.step direction)) = none) := by
  obtain ⟨⟨hpush, hdestroy⟩, hfront⟩ :=
    resolve_closed level pistonPos direction extending hs pd hpd r h
  have hp : ∀ q ∈ r.toPush, ShiftInvariant.Stamped.kindOf (level.blockAt q) = none := by
    intro q hq
    cases hk : ShiftInvariant.Stamped.kindOf (level.blockAt q) with
    | none => rfl
    | some k =>
      have := (hpush q hq).1.2
      rw [isPushable_of_kindOf hk] at this
      cases this
  have hd : ∀ q ∈ r.toDestroy, ShiftInvariant.Stamped.kindOf (level.blockAt q) = none := by
    intro q hq
    cases hk : ShiftInvariant.Stamped.kindOf (level.blockAt q) with
    | none => rfl
    | some k => exact absurd (hdestroy q hq) (push_of_kindOf hk)
  have hcov : ∀ x, ResolverCtx.Cov ⟨level, pistonPos, pd⟩ r x →
      ShiftInvariant.Stamped.kindOf (level.blockAt x) = none := by
    rintro x (hx | hx | hx)
    · exact hp x hx
    · exact hd x hx
    · exact ShiftInvariant.kindOf_of_isAir hx
  exact ⟨fun q hq => ⟨hp q hq, hcov _ (hpush q hq).2⟩, hd,
    fun he => hcov _ (hfront he)⟩

end PistonMotion

namespace ShiftInvariant

open Stamped (kindOf)

/-- No block that may stand in a level of the classes is slime or honey. -/
theorem isSticky_of_good {K : Kinds} {b : Block} (h : Good K b) :
    PistonMotion.isSticky b = false := by
  cases hs : PistonMotion.isSticky b
  · rfl
  · exfalso
    rcases (PistonMotion.isSticky_iff b).1 hs with e | e
    all_goals
      cases b <;> first
        | (cases e <;> done)
        | (rename_i i
           cases i <;> first
             | (cases e <;> done)
             | exact absurd (h.ok rfl) Bool.false_ne_true)
        | (rename_i i _
           cases i <;> first
             | (cases e <;> done)
             | exact absurd (h.ok rfl) Bool.false_ne_true)

/-- **A level of the classes has no slime and no honey**, so the closure of the resolver holds
on it. -/
theorem noSticky_of_joint {K : Kinds} {l : Level} (hl : Joint K l) (q : Pos) :
    PistonMotion.isSticky (l.blockAt q) = false :=
  isSticky_of_good (hl.blocks q).good

end ShiftInvariant

end Redstone

assert_standard_axioms Redstone.PistonMotion.resolve_closed
assert_standard_axioms Redstone.PistonMotion.resolve_containerFree
assert_standard_axioms Redstone.PistonMotion.isPushable_of_kindOf
assert_standard_axioms Redstone.ShiftInvariant.noSticky_of_joint
