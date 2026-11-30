import Redstone.Proof.Quiescent
import Redstone.Proof.Axioms

/-!
# A game tick commutes with the time shift: the framework

The first part of the proof that `Redstone/Lemmas/ShiftInvariant.lean` states: the class of
levels, the predicates that say that a reaction commutes with the time shift, the rules by
which they are combined, and the proof for everything a game tick does that is not the
reaction of one particular block (`Redstone/Mechanics/Update`, `Power` and `Tick`). The
reactions of the blocks are in the other files of this directory, one file per component, and
the theorem is in `Redstone/Lemmas/ShiftInvariant.lean`. That file says what is proved and what
is left out; this one says how.

## The two levels that are compared

`Level.shiftR l dt dc g` is `l.shift dt dc` with the state `g` of the level's random number
generator. Every statement compares a reaction on a level `l` with the same reaction on
`l.shiftR dt dc g`, in one of two modes, given by the Boolean `m` that every predicate carries:

* `m = false`, *exact*: `g` is the generator of `l`, so the second level is `l.shift dt dc`,
  and the two levels after the reaction have the same generator again. This is the hypothesis
  of `Rules.periodic_of_shiftInvariant`, for the cycle certificate `Rules.Cycle`.
* `m = true`, *up to the random number generator*: `g` is any state, and nothing is said about
  the generators afterwards. This is the hypothesis of `Rules.periodic_upToRandom`, for the
  certificate `Rules.CycleUpToRandom` of a clock with pistons, each stroke of which draws a
  random number for its sound.

In both modes the reaction returns the same value on both levels. So a reaction whose *result*
depends on a random number cannot be proved in the mode `m = true`, and none of the allowed
blocks has one: they draw random numbers and drop them.

## The predicates

* `Inv m dt dc Q x` says that the state transformer `x` commutes with the shift on calm
  levels, keeps them calm, and returns the same result on both sides, which satisfies `Q`.
  `InvM` is the same for a reaction, in every environment whose behaviours of the allowed
  blocks are themselves good (`EnvOK`). `Rel` and `RelM` are the two-sided forms, needed where
  a reaction first reads the level (`InvM.get_bind`).
* These predicates are closed under `bind`, `pure`, `if`, `forM`, `forIn` and the rest of what
  `do` blocks are made of, and the tactic `inv` applies those rules together with the lemmas
  already proved for the parts.
* The order of the due ticks is invariant because every comparison in it is
  (`ScheduledTickOf.dueInOrder_shift`).

The definitions the lemmas are about are made irreducible, locally, once their lemma is
proved, so that the tactic fails fast on a lemma that does not fit; `shift_invariant_opaque`
does the same in the files that follow.
-/

namespace Redstone

namespace ShiftInvariant

theorem ite_pos {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : c) : ite c t e = t := by
  simp [h]

theorem ite_neg {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : ¬c) : ite c t e = e := by
  simp [h]

end ShiftInvariant

open ShiftInvariant (ite_pos ite_neg)

/-! ### The shift and the fields it leaves alone -/

namespace Level

variable (l : Level) (dt dc : ℕ)

@[simp] theorem entities_shift : (l.shift dt dc).entities = l.entities := rfl
@[simp] theorem updateStack_shift : (l.shift dt dc).updateStack = l.updateStack := rfl
@[simp] theorem updatesAdded_shift : (l.shift dt dc).updatesAdded = l.updatesAdded := rfl
@[simp] theorem blockEvents_shift : (l.shift dt dc).blockEvents = l.blockEvents := rfl
@[simp] theorem blockDrops_shift : (l.shift dt dc).blockDrops = l.blockDrops := rfl
@[simp] theorem supportAttrs_shift : (l.shift dt dc).supportAttrs = l.supportAttrs := rfl
@[simp] theorem isRedstoneConductor_shift :
    (l.shift dt dc).isRedstoneConductor = l.isRedstoneConductor := rfl
@[simp] theorem gameTime_shift : (l.shift dt dc).gameTime = l.gameTime + dt := rfl
@[simp] theorem ticks_shift : (l.shift dt dc).ticks = l.ticks.map (·.shift dt dc) := rfl
@[simp] theorem ticksToRun_shift :
    (l.shift dt dc).ticksToRun = l.ticksToRun.map (·.shift dt dc) := rfl
@[simp] theorem recentTorchToggles_shift :
    (l.shift dt dc).recentTorchToggles = l.recentTorchToggles.map fun e => (e.1, e.2 + dt) := rfl

@[simp] theorem willTickThisTick_shift (p : Pos) (b : BlockId) :
    (l.shift dt dc).willTickThisTick p b = l.willTickThisTick p b := by
  simp [willTickThisTick, List.any_map, Function.comp_def, ScheduledTickOf.shift]

@[simp] theorem hasScheduledTick_shift (p : Pos) (b : BlockId) :
    (l.shift dt dc).hasScheduledTick p b = l.hasScheduledTick p b := by
  simp [hasScheduledTick, List.any_map, Function.comp_def, ScheduledTickOf.shift]

/-- The level `l.shift dt dc` with the state `g` of the random number generator: the level the
lemmas of `Redstone/Lemmas/ShiftInvariant` compare `l` with. -/
def shiftR (l : Level) (dt dc : ℕ) (g : JavaRandom) : Level := (l.shift dt dc).withRandom g

variable (g : JavaRandom)

/-- With the generator of the level itself, `shiftR` is `shift`. -/
theorem shiftR_random : l.shiftR dt dc l.random = l.shift dt dc := rfl

theorem shiftR_withRandom (g' : JavaRandom) :
    (l.shiftR dt dc g).withRandom g' = l.shiftR dt dc g' := rfl

@[simp] theorem random_shiftR : (l.shiftR dt dc g).random = g := rfl
@[simp] theorem blockAt_shiftR : (l.shiftR dt dc g).blockAt = l.blockAt := rfl
@[simp] theorem world_shiftR : (l.shiftR dt dc g).world = l.world := rfl
@[simp] theorem blockEntities_shiftR : (l.shiftR dt dc g).blockEntities = l.blockEntities := rfl
@[simp] theorem overflow_shiftR : (l.shiftR dt dc g).overflow = l.overflow := rfl
@[simp] theorem entities_shiftR : (l.shiftR dt dc g).entities = l.entities := rfl
@[simp] theorem updateStack_shiftR : (l.shiftR dt dc g).updateStack = l.updateStack := rfl
@[simp] theorem updatesAdded_shiftR : (l.shiftR dt dc g).updatesAdded = l.updatesAdded := rfl
@[simp] theorem blockEvents_shiftR : (l.shiftR dt dc g).blockEvents = l.blockEvents := rfl
@[simp] theorem blockDrops_shiftR : (l.shiftR dt dc g).blockDrops = l.blockDrops := rfl
@[simp] theorem supportAttrs_shiftR : (l.shiftR dt dc g).supportAttrs = l.supportAttrs := rfl
@[simp] theorem isRedstoneConductor_shiftR :
    (l.shiftR dt dc g).isRedstoneConductor = l.isRedstoneConductor := rfl
@[simp] theorem gameTime_shiftR : (l.shiftR dt dc g).gameTime = l.gameTime + dt := rfl
@[simp] theorem ticks_shiftR : (l.shiftR dt dc g).ticks = l.ticks.map (·.shift dt dc) := rfl
@[simp] theorem ticksToRun_shiftR :
    (l.shiftR dt dc g).ticksToRun = l.ticksToRun.map (·.shift dt dc) := rfl
@[simp] theorem recentTorchToggles_shiftR :
    (l.shiftR dt dc g).recentTorchToggles =
      l.recentTorchToggles.map fun e => (e.1, e.2 + dt) := rfl
@[simp] theorem handlingTick_shiftR : (l.shiftR dt dc g).handlingTick = l.handlingTick := rfl
@[simp] theorem tickedBlockEntities_shiftR :
    (l.shiftR dt dc g).tickedBlockEntities = l.tickedBlockEntities := rfl

@[simp] theorem willTickThisTick_shiftR (p : Pos) (b : BlockId) :
    (l.shiftR dt dc g).willTickThisTick p b = l.willTickThisTick p b :=
  willTickThisTick_shift l dt dc p b

@[simp] theorem hasScheduledTick_shiftR (p : Pos) (b : BlockId) :
    (l.shiftR dt dc g).hasScheduledTick p b = l.hasScheduledTick p b :=
  hasScheduledTick_shift l dt dc p b

end Level

/-! ### The order of the due ticks -/

namespace ScheduledTickOf

variable {α : Type} (dt dc : ℕ)

theorem shift_injective : Function.Injective (shift dt dc : ScheduledTickOf α → _) := by
  intro a b h
  cases a
  cases b
  simp only [shift, mk.injEq, Nat.add_right_cancel_iff] at h
  simp only [mk.injEq]
  exact h

@[simp] theorem intraLE_shift (a b : ScheduledTickOf α) :
    (a.shift dt dc).intraLE (b.shift dt dc) = a.intraLE b := by
  change (decide (a.priority.value < b.priority.value) ||
    (a.priority.value == b.priority.value && decide (a.order + dc ≤ b.order + dc))) = _
  simp only [Nat.add_le_add_iff_right]
  rfl

@[simp] theorem drainLE_shift (a b : ScheduledTickOf α) :
    (a.shift dt dc).drainLE (b.shift dt dc) = a.drainLE b := by
  have h : (a.trigger + dt == b.trigger + dt) = (a.trigger == b.trigger) := by
    rw [Bool.eq_iff_iff]
    simp
  change (decide (a.trigger + dt < b.trigger + dt) ||
    (a.trigger + dt == b.trigger + dt && (a.shift dt dc).intraLE (b.shift dt dc))) = _
  simp only [h, intraLE_shift, Nat.add_lt_add_iff_right]
  rfl

@[simp] theorem chunk_shift (t : ScheduledTickOf α) : (t.shift dt dc).chunk = t.chunk := rfl

theorem insertSorted_shift (t : ScheduledTickOf α) (q : List (ScheduledTickOf α)) :
    insertSorted (t.shift dt dc) (q.map (shift dt dc)) = (insertSorted t q).map (shift dt dc) := by
  induction q with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, insertSorted, drainLE_shift]
    split
    · rfl
    · simp [ih]

/-- The shift on the queue of a chunk. -/
def shiftQueue (c : (ℤ × ℤ) × List (ScheduledTickOf α)) : (ℤ × ℤ) × List (ScheduledTickOf α) :=
  (c.1, c.2.map (shift dt dc))

theorem addToQueues_shift (t : ScheduledTickOf α) (qs : List ((ℤ × ℤ) × List (ScheduledTickOf α))) :
    addToQueues (t.shift dt dc) (qs.map (shiftQueue dt dc)) =
      (addToQueues t qs).map (shiftQueue dt dc) := by
  induction qs with
  | nil => rfl
  | cons c qs ih =>
    obtain ⟨c, q⟩ := c
    by_cases h : c = t.chunk
    · have e1 : addToQueues (t.shift dt dc) (List.map (shiftQueue dt dc) ((c, q) :: qs)) =
          (c, insertSorted (t.shift dt dc) (q.map (shift dt dc))) ::
            qs.map (shiftQueue dt dc) := by
        change (if c = t.chunk then _ else _) = _
        rw [ite_pos h]
      have e2 : addToQueues t ((c, q) :: qs) = (c, insertSorted t q) :: qs := by
        change (if c = t.chunk then _ else _) = _
        rw [ite_pos h]
      rw [e1, e2, insertSorted_shift]
      rfl
    · have e1 : addToQueues (t.shift dt dc) (List.map (shiftQueue dt dc) ((c, q) :: qs)) =
          (c, q.map (shift dt dc)) ::
            addToQueues (t.shift dt dc) (qs.map (shiftQueue dt dc)) := by
        change (if c = t.chunk then _ else _) = _
        rw [ite_neg h]
      have e2 : addToQueues t ((c, q) :: qs) = (c, q) :: addToQueues t qs := by
        change (if c = t.chunk then _ else _) = _
        rw [ite_neg h]
      rw [e1, e2, ih]
      rfl

theorem foldl_addToQueues_shift (ts : List (ScheduledTickOf α))
    (qs : List ((ℤ × ℤ) × List (ScheduledTickOf α))) :
    (ts.map (shift dt dc)).foldl (fun qs t => addToQueues t qs) (qs.map (shiftQueue dt dc)) =
      (ts.foldl (fun qs t => addToQueues t qs) qs).map (shiftQueue dt dc) := by
  induction ts generalizing qs with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.foldl_cons, addToQueues_shift, ih]

theorem pickQueue_shift (qs : List (List (ScheduledTickOf α))) :
    pickQueue (qs.map (List.map (shift dt dc))) =
      (pickQueue qs).map fun r => (r.1.map (shift dt dc), r.2.map (List.map (shift dt dc))) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | nil => simpa [pickQueue] using ih
    | cons t ts =>
      simp only [List.map_cons, pickQueue, ih]
      cases pickQueue qs with
      | none => rfl
      | some r =>
        obtain ⟨r, rest⟩ := r
        cases r with
        | nil => rfl
        | cons u us =>
          simp only [Option.map_some, List.map_cons, intraLE_shift]
          split <;> rfl

theorem takeUpTo_shift (bound : Option (ScheduledTickOf α)) (ts : List (ScheduledTickOf α)) :
    takeUpTo (bound.map (shift dt dc)) (ts.map (shift dt dc)) =
      ((takeUpTo bound ts).1.map (shift dt dc), (takeUpTo bound ts).2.map (shift dt dc)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hb : (bound.map (shift dt dc)).all (t.shift dt dc).intraLE = bound.all t.intraLE := by
      cases bound <;> simp
    simp only [List.map_cons, takeUpTo, hb, ih]
    split <;> rfl

theorem mergeQueues_succ (fuel : ℕ) (qs : List (List (ScheduledTickOf α))) :
    mergeQueues (fuel + 1) qs =
      match pickQueue qs with
      | none => []
      | some ([], _) => []
      | some (t :: ts, rest) =>
        t :: (takeUpTo ((pickQueue rest).bind fun x => x.1.head?) ts).1 ++
          mergeQueues fuel
            ((takeUpTo ((pickQueue rest).bind fun x => x.1.head?) ts).2 :: rest) := by
  rw [mergeQueues]
  cases pickQueue qs with
  | none => rfl
  | some r =>
    obtain ⟨r, rest⟩ := r
    cases r <;> rfl

theorem mergeQueues_shift (fuel : ℕ) (qs : List (List (ScheduledTickOf α))) :
    mergeQueues fuel (qs.map (List.map (shift dt dc))) =
      (mergeQueues fuel qs).map (shift dt dc) := by
  induction fuel generalizing qs with
  | zero => rfl
  | succ fuel ih =>
    rw [mergeQueues_succ, mergeQueues_succ, pickQueue_shift]
    cases pickQueue qs with
    | none => rfl
    | some r =>
      obtain ⟨r, rest⟩ := r
      cases r with
      | nil => rfl
      | cons t ts =>
        have hb : (pickQueue (rest.map (List.map (shift dt dc)))).bind (fun x => x.1.head?) =
            ((pickQueue rest).bind fun x => x.1.head?).map (shift dt dc) := by
          rw [pickQueue_shift]
          cases pickQueue rest with
          | none => rfl
          | some r => obtain ⟨r, rest⟩ := r; cases r <;> rfl
        simp only [Option.map_some, List.map_cons]
        rw [hb, takeUpTo_shift]
        simp only [List.map_append, List.map_cons, ← ih]

theorem dueInOrder_shift (now : ℕ) (ts : List (ScheduledTickOf α)) :
    dueInOrder (now + dt) (ts.map (shift dt dc)) = (dueInOrder now ts).map (shift dt dc) := by
  have hf : (ts.map (shift dt dc)).filter (fun t => decide (t.trigger ≤ now + dt)) =
      (ts.filter fun t => decide (t.trigger ≤ now)).map (shift dt dc) := by
    rw [List.filter_map]
    congr 2
    funext t
    simp [shift]
  simp only [dueInOrder, hf, List.length_map]
  have h := foldl_addToQueues_shift dt dc (ts.filter fun t => decide (t.trigger ≤ now)) []
  simp only [List.map_nil] at h
  rw [h, List.map_map]
  have hq : (fun x : (ℤ × ℤ) × List (ScheduledTickOf α) => x.2) ∘ shiftQueue dt dc =
      List.map (shift dt dc) ∘ fun x => x.2 := rfl
  rw [hq, ← List.map_map, mergeQueues_shift]

theorem contains_shift (ts : List (ScheduledTickOf α)) [DecidableEq α] (t : ScheduledTickOf α) :
    (ts.map (shift dt dc)).contains (t.shift dt dc) = ts.contains t := by
  have := List.mem_map_of_injective (shift_injective (α := α) dt dc) (a := t) (l := ts)
  rw [Bool.eq_iff_iff]
  simpa using this

end ScheduledTickOf

/-! ### The levels the theorem is about -/

namespace ShiftInvariant

/-- The blocks without properties that are allowed: the block of redstone, and those whose
behaviour is that of `BlockBehaviour` itself (`Behaviour.inert`), which have no block entity
and leave nothing but their loot when they break. Air, stone and the other full blocks a
circuit is built of are among them. A crafting table, a smithing table, a cartography table
and a pumpkin are not: they answer a use (`Redstone.Component.Ground`). -/
def plainOK : Blocks.Plain.Id → Bool
  | .air | .stone | .granite | .polished_granite | .diorite | .polished_diorite | .andesite
  | .polished_andesite | .dirt | .coarse_dirt | .cobblestone | .oak_planks | .spruce_planks
  | .birch_planks | .jungle_planks | .acacia_planks | .cherry_planks | .dark_oak_planks
  | .pale_oak_planks | .mangrove_planks | .poplar_planks | .bamboo_planks | .bamboo_mosaic
  | .bedrock | .glass | .lapis_block | .sandstone | .chiseled_sandstone | .cut_sandstone
  | .white_wool | .orange_wool | .magenta_wool | .light_blue_wool | .yellow_wool | .lime_wool
  | .pink_wool | .gray_wool | .light_gray_wool | .cyan_wool | .purple_wool | .blue_wool
  | .brown_wool | .green_wool | .red_wool | .black_wool | .gold_block | .iron_block | .bricks
  | .bookshelf | .mossy_cobblestone | .obsidian | .diamond_block
  | .snow_block | .clay | .netherrack | .soul_soil | .glowstone | .white_stained_glass
  | .orange_stained_glass | .magenta_stained_glass | .light_blue_stained_glass
  | .yellow_stained_glass | .lime_stained_glass | .pink_stained_glass | .gray_stained_glass
  | .light_gray_stained_glass | .cyan_stained_glass | .purple_stained_glass
  | .blue_stained_glass | .brown_stained_glass | .green_stained_glass | .red_stained_glass
  | .black_stained_glass | .stone_bricks | .mossy_stone_bricks | .cracked_stone_bricks
  | .chiseled_stone_bricks | .packed_mud | .mud_bricks | .melon | .resin_block
  | .resin_bricks | .chiseled_resin_bricks | .nether_bricks | .end_stone | .emerald_block
  | .redstone_block | .quartz_block | .chiseled_quartz_block | .white_terracotta
  | .orange_terracotta | .magenta_terracotta | .light_blue_terracotta | .yellow_terracotta
  | .lime_terracotta | .pink_terracotta | .gray_terracotta | .light_gray_terracotta
  | .cyan_terracotta | .purple_terracotta | .blue_terracotta | .brown_terracotta
  | .green_terracotta | .red_terracotta | .black_terracotta | .prismarine | .prismarine_bricks
  | .dark_prismarine | .sea_lantern | .terracotta | .coal_block | .packed_ice | .red_sandstone
  | .chiseled_red_sandstone | .cut_red_sandstone | .smooth_stone | .smooth_sandstone
  | .smooth_quartz | .smooth_red_sandstone | .purpur_block | .end_stone_bricks
  | .nether_wart_block | .red_nether_bricks | .structure_void | .white_concrete
  | .orange_concrete | .magenta_concrete | .light_blue_concrete | .yellow_concrete
  | .lime_concrete | .pink_concrete | .gray_concrete | .light_gray_concrete | .cyan_concrete
  | .purple_concrete | .blue_concrete | .brown_concrete | .green_concrete | .red_concrete
  | .black_concrete | .dried_kelp_block | .dead_tube_coral_block | .dead_brain_coral_block
  | .dead_bubble_coral_block | .dead_fire_coral_block | .dead_horn_coral_block | .blue_ice
  | .void_air | .cave_air | .fletching_table
  | .warped_wart_block | .shroomlight | .crimson_planks | .warped_planks | .honeycomb_block
  | .netherite_block | .ancient_debris | .crying_obsidian | .lodestone | .blackstone
  | .polished_blackstone | .polished_blackstone_bricks | .cracked_polished_blackstone_bricks
  | .chiseled_polished_blackstone | .gilded_blackstone | .chiseled_nether_bricks
  | .cracked_nether_bricks | .quartz_bricks | .amethyst_block | .tuff | .polished_tuff
  | .chiseled_tuff | .tuff_bricks | .chiseled_tuff_bricks | .sulfur | .polished_sulfur
  | .sulfur_bricks | .chiseled_sulfur | .cinnabar | .polished_cinnabar | .cinnabar_bricks
  | .chiseled_cinnabar | .calcite | .tinted_glass | .waxed_copper_block
  | .waxed_exposed_copper | .waxed_weathered_copper | .waxed_oxidized_copper
  | .waxed_cut_copper | .waxed_exposed_cut_copper | .waxed_weathered_cut_copper
  | .waxed_oxidized_cut_copper | .waxed_chiseled_copper | .waxed_exposed_chiseled_copper
  | .waxed_weathered_chiseled_copper | .waxed_oxidized_chiseled_copper | .dripstone_block
  | .moss_block | .cobbled_deepslate | .polished_deepslate | .deepslate_tiles
  | .deepslate_bricks | .chiseled_deepslate | .cracked_deepslate_bricks
  | .cracked_deepslate_tiles | .smooth_basalt | .raw_iron_block | .raw_copper_block
  | .raw_gold_block | .reinforced_deepslate | .pale_moss_block => true
  | _ => false

/-- The blocks of the levels for which the commutation is proved. Without properties: the
blocks of `plainOK`. With properties and the behaviour of `BlockBehaviour` itself: logs and the
other pillars, glazed terracotta, the hay bale. The components: the repeater, the redstone
torch on the floor or on a wall, redstone dust, the comparator, the observer, the redstone
lamp, the lever, the buttons, the copper bulbs, the note block, and the pistons: the base
(sticky or not), the head and the moving block. -/
def allowed : Block → Bool
  | .plain i => plainOK i
  | .rotatedPillar _ _ | .glazedTerracotta _ _ | .hay _ => true
  | .repeater _ | .redstoneTorch _ | .redstoneWallTorch _ => true
  | .redstoneWire _ | .comparator _ | .observer _ | .redstoneLamp _ | .lever _ => true
  | .button _ _ | .copperBulb _ _ | .weatheringCopperBulb _ _ | .note _ => true
  | .pistonBase _ _ | .pistonHead _ | .movingPiston _ => true
  | _ => false

theorem allowed_air : allowed .AIR = true := rfl

/-- An allowed block holds no fluid, so that what is left when it is removed is air. -/
theorem fluidBlock_of_allowed {b : Block} (h : allowed b = true) : b.fluidBlock = .AIR := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl
    | (rename_i i; cases i <;> first | exact absurd h Bool.false_ne_true | rfl)

theorem allowed_fluidBlock {b : Block} (h : allowed b = true) : allowed b.fluidBlock = true := by
  rw [fluidBlock_of_allowed h]
  rfl

/-- An allowed block releases nothing besides its loot when it breaks: no experience and no
silverfish. -/
theorem afterBreak_of_allowed {b : Block} (h : allowed b = true) :
    Entity.Tnt.afterBreak b.id = .nothing := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl
    | (rename_i i; cases i <;> first | exact absurd h Bool.false_ne_true | rfl)
    | (rename_i i _; cases i <;> rfl)

/-- An allowed block has no water in it to lose. -/
theorem clearWaterlogged_of_allowed {b : Block} (h : allowed b = true) :
    b.clearWaterlogged = b := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl

/-- The block entities of the levels for which the commutation is proved: that of a
comparator, and that of a block a piston is moving, if the block it moves is allowed. -/
def beOK : BlockEntity → Bool
  | .comparator _ => true
  | .piston d => allowed d.movedState
  | _ => false

/-- Every block of the list is allowed. -/
@[reducible] def AllOK (bs : List Block) : Prop := ∀ b ∈ bs, allowed b = true

theorem allOK_nil : AllOK [] := fun _ h => nomatch h

theorem allOK_snoc {bs : List Block} {b : Block} (h : AllOK bs) (hb : allowed b = true) :
    AllOK (bs ++ [b]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]
    exact hb

theorem beOK_of_all {o : Option BlockEntity} (h : o.all beOK = true) {be : BlockEntity}
    (heq : o = some be) : beOK be = true := by
  subst heq
  exact h

/-- The block entity the game creates for an allowed block, if it creates one, is allowed. -/
theorem newBlockEntity_of_allowed {b : Block} (h : allowed b = true) :
    (BlockEntity.new? b.id).all beOK = true := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl
    | (rename_i i; cases i <;> first | exact absurd h Bool.false_ne_true | rfl)
    | (rename_i i _; cases i <;> rfl)

/-- A neighbour update that only carries allowed block states. -/
@[reducible] def UpdOK : NeighborUpdate → Prop
  | .shape _ neighborState _ _ _ _ => allowed neighborState = true
  | .full state _ _ _ => allowed state = true
  | _ => True

/-- The levels for which the commutation is proved: every block is allowed, every block entity
is allowed, and the level has no entity, no scheduled fluid tick, no random ticks, and the game
rule `block_drops` off. With the rule on, a repeater that loses the block below it becomes an
item entity, and the level after that is not in the class. -/
def Calm (l : Level) : Prop :=
  (∀ p, allowed (l.blockAt p) = true) ∧ l.entities = [] ∧
    (∀ p be, l.blockEntities p = some be → beOK be = true) ∧
    l.fluidTicks = [] ∧ l.fluidTicksToRun = [] ∧
    (l.randomTickSpeed = 0 ∧ l.blockDrops = false) ∧ (∀ u ∈ l.updateStack, UpdOK u) ∧
    ∀ u ∈ l.updatesAdded, UpdOK u

namespace Calm

variable {l : Level} (h : Calm l)

include h

theorem blocks (p : Pos) : allowed (l.blockAt p) = true := h.1 p
theorem noEntities : l.entities = [] := h.2.1
theorem bes {p : Pos} {be : BlockEntity} (hp : l.blockEntities p = some be) : beOK be = true :=
  h.2.2.1 p be hp
theorem noFluidTicks : l.fluidTicks = [] := h.2.2.2.1
theorem noFluidTicksToRun : l.fluidTicksToRun = [] := h.2.2.2.2.1
theorem noRandomTicks : l.randomTickSpeed = 0 := h.2.2.2.2.2.1.1
theorem noDrops : l.blockDrops = false := h.2.2.2.2.2.1.2

end Calm

theorem updOK_nil : ∀ u ∈ ([] : List NeighborUpdate), UpdOK u := fun _ h => nomatch h

/-- What a state transformer does to a level, as a pair. -/
def run {α : Type} (x : StateM Level α) (l : Level) : α × Level := x l

/-- The postcondition that holds of everything. -/
abbrev T {α : Type} : α → Prop := fun _ => True

/-- The block entity that was read, if there was one, is allowed. -/
@[reducible] def OptBE (o : Option BlockEntity) : Prop := o.all beOK = true

section Framework

variable (m : Bool) (dt dc : ℕ)

/-- `x` on a calm level `l` and `x'` on the level `l.shiftR dt dc g` (with `g` the generator
of `l` if `m` is false): the results are related by `S`, the level after `x'` is the level
after `x`, shifted, with some state of the generator (its own if `m` is false), and the level
after `x` is calm. -/
def Rel {α : Type} (S : α → α → Prop) (x x' : StateM Level α) : Prop :=
  ∀ l g, Calm l → (m = false → g = l.random) →
    S (run x l).1 (run x' (l.shiftR dt dc g)).1 ∧
      (∃ g', (m = false → g' = (run x l).2.random) ∧
        (run x' (l.shiftR dt dc g)).2 = (run x l).2.shiftR dt dc g') ∧
      Calm (run x l).2

/-- `x` commutes with the shift on calm levels, keeps them calm, gives the same result on the
level and on the shifted level, and the result satisfies `Q`. -/
def Inv {α : Type} (Q : α → Prop) (x : StateM Level α) : Prop :=
  Rel m dt dc (fun a a' => a = a' ∧ Q a) x x

/-- The reactions of a closed behaviour that a game tick of a calm level can reach commute
with the shift, its signals do not depend on the clocks, and the block entity it creates is
allowed. -/
structure HooksOK (B : BehaviourOf (StateM Level)) : Prop where
  signal : ∀ l g p d, B.signal (l.shiftR dt dc g) p d = B.signal l p d
  directSignal : ∀ l g p d, B.directSignal (l.shiftR dt dc g) p d = B.directSignal l p d
  analogSignal : ∀ l g p d, B.analogSignal (l.shiftR dt dc g) p d = B.analogSignal l p d
  newBlockEntity : B.newBlockEntity.all beOK = true
  neighborChanged : ∀ p b mv, Inv m dt dc T (B.neighborChanged p b mv)
  onPlace : ∀ p o mv, Inv m dt dc T (B.onPlace p o mv)
  affectNeighborsAfterRemoval : ∀ p mv, Inv m dt dc T (B.affectNeighborsAfterRemoval p mv)
  updateShape : ∀ p d q s, allowed s = true →
    Inv m dt dc (fun b => allowed b = true) (B.updateShape p d q s)
  updateIndirectNeighbourShapes : ∀ p f n,
    Inv m dt dc T (B.updateIndirectNeighbourShapes p f n)
  tick : ∀ p, Inv m dt dc T (B.tick p)
  triggerEvent : ∀ p a b, Inv m dt dc T (B.triggerEvent p a b)
  preRemoveSideEffects : ∀ p, Inv m dt dc T (B.preRemoveSideEffects p)
  blockEntityTick : ∀ p, Inv m dt dc T (B.blockEntityTick p)
  useWithoutItem : ∀ p d, Inv m dt dc T (B.useWithoutItem p d)

/-- The environment gives every allowed block a behaviour whose reactions commute with the
shift, and its game events do too. -/
def EnvOK (env : Env) : Prop :=
  (∀ b, allowed b = true → HooksOK m dt dc (env.block b)) ∧
    ∀ n p c, Inv m dt dc T (env.gameEvent n p c)

/-- `Rel` for reactions, in every good environment. -/
def RelM {α : Type} (S : α → α → Prop) (x x' : M α) : Prop :=
  ∀ env, EnvOK m dt dc env → Rel m dt dc S (x.run env) (x'.run env)

/-- `Inv` for reactions, in every good environment. -/
def InvM {α : Type} (Q : α → Prop) (x : M α) : Prop :=
  RelM m dt dc (fun a a' => a = a' ∧ Q a) x x

end Framework

section Combinators

variable {m : Bool} {dt dc : ℕ} {α β : Type}

theorem Rel.bind {S : α → α → Prop} {S' : β → β → Prop} {x x' : StateM Level α}
    {f f' : α → StateM Level β} (hx : Rel m dt dc S x x')
    (hf : ∀ a a', S a a' → Rel m dt dc S' (f a) (f' a')) :
    Rel m dt dc S' (x >>= f) (x' >>= f') := by
  intro l g hl hg
  obtain ⟨h1, ⟨g', hg', h2⟩, h3⟩ := hx l g hl hg
  have e : ∀ (y : StateM Level α) (k : α → StateM Level β) s,
      run (y >>= k) s = run (k (run y s).1) (run y s).2 := fun _ _ _ => rfl
  rw [e, e, h2]
  exact hf _ _ h1 _ g' h3 hg'

theorem RelM.bind {S : α → α → Prop} {S' : β → β → Prop} {x x' : M α} {f f' : α → M β}
    (hx : RelM m dt dc S x x') (hf : ∀ a a', S a a' → RelM m dt dc S' (f a) (f' a')) :
    RelM m dt dc S' (x >>= f) (x' >>= f') :=
  fun env henv => Rel.bind (hx env henv) fun a a' h => hf a a' h env henv

theorem InvM.bind {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvM m dt dc Q x) (hf : ∀ a, Q a → InvM m dt dc R (f a)) :
    InvM m dt dc R (x >>= f) :=
  RelM.bind hx (by rintro a _ ⟨rfl, ha⟩; exact hf a ha)

theorem InvM.pure {Q : α → Prop} {a : α} (h : Q a) : InvM m dt dc Q (pure a : M α) :=
  fun _ _ _ g hl hg => ⟨⟨rfl, h⟩, ⟨g, hg, rfl⟩, hl⟩

theorem InvM.mono {Q R : α → Prop} {x : M α} (h : ∀ a, Q a → R a) (hx : InvM m dt dc Q x) :
    InvM m dt dc R x :=
  fun env henv l g hl hg => ⟨⟨(hx env henv l g hl hg).1.1, h _ (hx env henv l g hl hg).1.2⟩,
    (hx env henv l g hl hg).2⟩

theorem InvM.discard {Q : α → Prop} {x : M α} (hx : InvM m dt dc Q x) :
    InvM m dt dc T (discard x) :=
  fun env henv l g hl hg => ⟨⟨rfl, trivial⟩, (hx env henv l g hl hg).2.1,
    (hx env henv l g hl hg).2.2⟩

/-- A reaction that begins by reading the level. -/
theorem InvM.get_bind {R : β → Prop} {f : Level → M β}
    (h : ∀ l g, Calm l → (m = false → g = l.random) →
      RelM m dt dc (fun a a' => a = a' ∧ R a) (f l) (f (l.shiftR dt dc g))) :
    InvM m dt dc R (get >>= f) :=
  fun env henv l g hl hg => h l g hl hg env henv l g hl hg

/-- A reaction that begins by reading the environment. -/
theorem InvM.read_bind {R : β → Prop} {f : Env → M β}
    (h : ∀ env, EnvOK m dt dc env → InvM m dt dc R (f env)) :
    InvM m dt dc R (read >>= f) :=
  fun env henv => h env henv env henv

theorem InvM.modify {f : Level → Level}
    (h : ∀ l g, Calm l → f (l.shiftR dt dc g) = (f l).shiftR dt dc g ∧ Calm (f l))
    (hr : ∀ l, (f l).random = l.random := by intro _; rfl) :
    InvM m dt dc T (modify f : M Unit) :=
  fun _ _ l g hl hg => ⟨⟨rfl, trivial⟩,
    ⟨g, fun hm => (hg hm).trans (hr l).symm, (h l g hl).1⟩, (h l g hl).2⟩

/-- A change of the state of the random number generator that does not look at anything
else. -/
theorem InvM.modify_random (φ : JavaRandom → JavaRandom) :
    InvM m dt dc T (_root_.modify (fun l : Level => { l with random := φ l.random }) : M Unit) :=
  fun _ _ _ g hl hg => ⟨⟨rfl, trivial⟩,
    ⟨φ g, fun hm => congrArg φ (hg hm), rfl⟩, hl⟩

theorem InvM.modifyGet {Q : α → Prop} {f : Level → α × Level}
    (h : ∀ l g, Calm l → (f l).1 = (f (l.shiftR dt dc g)).1 ∧
      (f (l.shiftR dt dc g)).2 = (f l).2.shiftR dt dc g ∧ Calm (f l).2 ∧ Q (f l).1)
    (hr : ∀ l, (f l).2.random = l.random := by intro _; rfl) :
    InvM m dt dc Q (modifyGet f : M α) :=
  fun _ _ l g hl hg => ⟨⟨(h l g hl).1, (h l g hl).2.2.2⟩,
    ⟨g, fun hm => (hg hm).trans (hr l).symm, (h l g hl).2.1⟩, (h l g hl).2.2.1⟩

theorem RelM.set {s s' : Level} (g' : JavaRandom) (h : s' = s.shiftR dt dc g')
    (hg' : m = false → g' = s.random) (hs : Calm s) :
    RelM m dt dc (fun a a' => a = a' ∧ T a) (set s : M PUnit) (set s') :=
  fun _ _ _ _ _ _ => ⟨⟨rfl, trivial⟩, ⟨g', hg', h⟩, hs⟩

theorem InvM.forM {l : List α} {f : α → M PUnit} (h : ∀ a ∈ l, InvM m dt dc T (f a)) :
    InvM m dt dc T (l.forM f) := by
  induction l with
  | nil => exact InvM.pure trivial
  | cons a l ih =>
    change InvM m dt dc T (f a >>= fun _ => l.forM f)
    exact InvM.bind (h a (List.mem_cons_self ..)) fun _ _ =>
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The state a step of a loop hands on, whether the loop goes on or stops. -/
def stepValue {β : Type} : ForInStep β → β
  | .done b => b
  | .yield b => b

/-- A `for` loop over a list whose every step keeps the property `Q` of the loop's state. -/
theorem InvM.forIn {Q : β → Prop} {l : List α} {f : α → β → M (ForInStep β)} {init : β}
    (hinit : Q init) (h : ∀ a ∈ l, ∀ b, Q b → InvM m dt dc (fun r => Q (stepValue r)) (f a b)) :
    InvM m dt dc Q (forIn l init f) := by
  induction l generalizing init with
  | nil => exact InvM.pure hinit
  | cons a l ih =>
    rw [List.forIn_cons]
    refine InvM.bind (h a (List.mem_cons_self ..) init hinit) fun r hr => ?_
    cases r with
    | done b => exact InvM.pure hr
    | yield b => exact ih hr fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- A fold over a list whose every step keeps the property `Q` of the accumulator. -/
theorem InvM.foldlM {Q : β → Prop} {l : List α} {f : β → α → M β} {init : β}
    (hinit : Q init) (h : ∀ a ∈ l, ∀ b, Q b → InvM m dt dc Q (f b a)) :
    InvM m dt dc Q (l.foldlM f init) := by
  induction l generalizing init with
  | nil => exact InvM.pure hinit
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact InvM.bind (h a (List.mem_cons_self ..) init hinit) fun b hb =>
      ih hb fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- A map over a list: every result has the property `Q` of the results of the steps. -/
theorem InvM.mapM {Q : β → Prop} {l : List α} {f : α → M β}
    (h : ∀ a ∈ l, InvM m dt dc Q (f a)) :
    InvM m dt dc (fun bs => ∀ b ∈ bs, Q b) (l.mapM f) := by
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact InvM.pure fun _ hb => nomatch hb
  | cons a l ih =>
    rw [List.mapM_cons]
    refine InvM.bind (h a (List.mem_cons_self ..)) fun b hb =>
      InvM.bind (ih fun c hc => h c (List.mem_cons_of_mem _ hc)) fun bs hbs => InvM.pure ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hb
    · exact hbs x hx

end Combinators


section Lift

variable {m : Bool} {dt dc : ℕ} {α : Type}

/-- A closed reaction, called from a reaction. -/
theorem InvM.lift {Q : α → Prop} {x : StateM Level α} (h : Inv m dt dc Q x) :
    InvM m dt dc Q (monadLift x : M α) :=
  fun _ _ => h

/-- A reaction that begins by reading the level, when what follows reads nothing that the
shift changes. -/
theorem InvM.get_bind' {β : Type} {R : β → Prop} {f : Level → M β}
    (h : ∀ l g, Calm l → f (l.shiftR dt dc g) = f l ∧ InvM m dt dc R (f l)) :
    InvM m dt dc R (get >>= f) :=
  InvM.get_bind fun l g hl _ => by rw [(h l g hl).1]; exact (h l g hl).2

theorem InvM.ite {Q : α → Prop} {c : Prop} [Decidable c] {x y : M α}
    (hx : c → InvM m dt dc Q x) (hy : ¬c → InvM m dt dc Q y) :
    InvM m dt dc Q (if c then x else y) := by
  by_cases hc : c
  · rw [ite_pos hc]
    exact hx hc
  · rw [ite_neg hc]
    exact hy hc

variable {B : BehaviourOf (StateM Level)} (h : HooksOK m dt dc B)

include h

theorem lift_neighborChanged {p : Pos} {b : BlockId} {mv : Bool} :
    InvM m dt dc T (liftM (B.neighborChanged p b mv) : M Unit) :=
  InvM.lift (h.neighborChanged p b mv)

theorem lift_onPlace {p : Pos} {o : Block} {mv : Bool} :
    InvM m dt dc T (liftM (B.onPlace p o mv) : M Unit) :=
  InvM.lift (h.onPlace p o mv)

theorem lift_affectNeighborsAfterRemoval {p : Pos} {mv : Bool} :
    InvM m dt dc T (liftM (B.affectNeighborsAfterRemoval p mv) : M Unit) :=
  InvM.lift (h.affectNeighborsAfterRemoval p mv)

theorem lift_updateShape {p q : Pos} {d : Direction} {s : Block} (hs : allowed s = true) :
    InvM m dt dc (fun b => allowed b = true) (liftM (B.updateShape p d q s) : M Block) :=
  InvM.lift (h.updateShape p d q s hs)

theorem lift_updateIndirectNeighbourShapes {p : Pos} {f n : ℕ} :
    InvM m dt dc T (liftM (B.updateIndirectNeighbourShapes p f n) : M Unit) :=
  InvM.lift (h.updateIndirectNeighbourShapes p f n)

theorem lift_tick {p : Pos} : InvM m dt dc T (liftM (B.tick p) : M Unit) :=
  InvM.lift (h.tick p)

theorem lift_triggerEvent {p : Pos} {a b : ℤ} :
    InvM m dt dc T (liftM (B.triggerEvent p a b) : M Bool) :=
  InvM.lift (h.triggerEvent p a b)

theorem lift_preRemoveSideEffects {p : Pos} :
    InvM m dt dc T (liftM (B.preRemoveSideEffects p) : M Unit) :=
  InvM.lift (h.preRemoveSideEffects p)

theorem lift_blockEntityTick {p : Pos} :
    InvM m dt dc T (liftM (B.blockEntityTick p) : M Unit) :=
  InvM.lift (h.blockEntityTick p)

theorem lift_useWithoutItem {p : Pos} {d : Direction} :
    InvM m dt dc T (liftM (B.useWithoutItem p d) : M Bool) :=
  InvM.lift (h.useWithoutItem p d)

end Lift

/-- Closes the postcondition of a `pure`: it holds trivially, by computation, by hypothesis, or
it says that a list of allowed blocks with one more allowed block is one. -/
macro "inv_pure" : tactic =>
  `(tactic| first
    | exact trivial | exact rfl | assumption | exact allOK_snoc (by assumption) (by assumption))

/-- Proves that a reaction commutes with the shift from the same fact about its parts: the
lemmas given in brackets, the hypotheses, and the reactions of allowed blocks. -/
syntax "inv" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| inv) => `(tactic| inv [])
  | `(tactic| inv [$ls,*]) => do
    let alts ← ls.getElems.mapM fun l => `(tacticSeq| with_reducible exact $l)
    let alts' ← ls.getElems.mapM fun l =>
      `(tacticSeq| with_reducible exact InvM.mono (fun _ _ => trivial) $l)
    `(tactic| repeat' first
      | with_reducible assumption
      | with_reducible exact trivial
      | ((with_reducible apply InvM.pure); inv_pure)
      $[| $alts]*
      | with_reducible apply InvM.discard
      | (with_reducible apply InvM.forM; intro _ _)
      | (with_reducible apply InvM.forIn (Q := AllOK) allOK_nil; intro _ _ _ _)
      | (with_reducible apply InvM.forIn (Q := T) trivial; intro _ _ _ _)
      | (with_reducible apply InvM.get_bind'; intro _ _ _; refine ⟨rfl, ?_⟩)
      | (with_reducible apply InvM.bind; rotate_left; intro _ _; rotate_right)
      | (with_reducible apply InvM.ite <;> intro _)
      | with_reducible exact lift_neighborChanged (by assumption)
      | with_reducible exact lift_onPlace (by assumption)
      | with_reducible exact lift_affectNeighborsAfterRemoval (by assumption)
      | with_reducible exact lift_updateShape (by assumption) (by assumption)
      | with_reducible exact lift_updateIndirectNeighbourShapes (by assumption)
      | with_reducible exact lift_tick (by assumption)
      | with_reducible exact lift_triggerEvent (by assumption)
      | with_reducible exact lift_preRemoveSideEffects (by assumption)
      | with_reducible exact lift_blockEntityTick (by assumption)
      | with_reducible exact lift_useWithoutItem (by assumption)
      $[| $alts']*
      | dsimp only
      | split)

/-- Makes the definitions of `Redstone/Mechanics` that have a lemma in
`Redstone/Lemmas/ShiftInvariant/Basic.lean` irreducible in the rest of the file, so that `inv`
fails fast where a lemma is missing. -/
macro "shift_invariant_opaque" : command =>
  `(attribute [local irreducible] Level.getBlock Level.isRedstoneConductorAt Level.behaviour
    Level.setOverflow
    Level.peekBlockEntity Level.setBlockEntity Level.removeBlockEntityTicker
    Level.addBlockEntityTicker Level.getBlockEntity Level.removeBlockEntity Level.scheduleTick
    Level.blockEvent Level.gameEvent Level.nextRandomInt Level.getDrops Level.popExperience
    Level.spawnAfterBreak Level.dropResources Level.enqueueUpdate Level.Core.addAndRun
    Level.Core.updateNeighborsAtExceptFromFacing Level.Core.updateNeighborsAt
    Level.Core.neighborChanged Level.Core.neighborChangedFor Level.Core.neighborShapeChanged
    Level.Core.updateNeighbourShapes Level.Core.updateNeighbourForOutputSignal
    Level.Core.setBlockInChunk Level.Core.setBlock Level.Core.destroyBlock
    Level.Core.removeBlock Level.Core.updateOrDestroy Level.Core.executeShapeUpdate
    Level.Core.runNext Level.runUpdatesLoop Level.runUpdates Level.updateNeighborsAt
    Level.updateNeighborsAtExceptFromFacing Level.neighborChanged Level.neighborChangedFor
    Level.updateNeighbourShapes Level.setBlock Level.destroyBlock Level.removeBlock
    Level.updateOrDestroy Level.getSignal Level.getDirectSignal Level.hasSignal
    Level.hasNeighborSignal Level.getBestNeighborSignal)

/-! ### Changing blocks -/

section Mechanics

open Level

variable {m : Bool} {dt dc : ℕ}

theorem getBlock_inv (p : Pos) : InvM m dt dc (fun b => allowed b = true) (getBlock p) :=
  fun _ _ _ g hl hg => ⟨⟨rfl, hl.blocks p⟩, ⟨g, hg, rfl⟩, hl⟩

theorem isRedstoneConductorAt_inv (p : Pos) : InvM m dt dc T (isRedstoneConductorAt p) :=
  fun _ _ _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

attribute [local irreducible] Level.getBlock Level.isRedstoneConductorAt

theorem behaviour_inv {b : Block} (hb : allowed b = true) :
    InvM m dt dc (HooksOK m dt dc) (behaviour b) :=
  fun _ henv _ g hl hg => ⟨⟨rfl, henv.1 b hb⟩, ⟨g, hg, rfl⟩, hl⟩

attribute [local irreducible] Level.behaviour

theorem setOverflow_inv : InvM m dt dc T setOverflow :=
  InvM.modify fun _ _ hl => ⟨rfl, hl⟩

attribute [local irreducible] Level.setOverflow

/-! ### Block entities -/

theorem peekBlockEntity_inv (p : Pos) : InvM m dt dc OptBE (peekBlockEntity p) := by
  intro _ _ l g hl hg
  refine ⟨⟨rfl, ?_⟩, ⟨g, hg, rfl⟩, hl⟩
  change (l.blockEntities p).all beOK = true
  cases e : l.blockEntities p with
  | none => rfl
  | some be => exact hl.bes e

attribute [local irreducible] Level.peekBlockEntity

theorem setBlockEntity_inv (p : Pos) {be : BlockEntity} (hbe : beOK be = true) :
    InvM m dt dc T (setBlockEntity p be) := by
  refine InvM.modify fun l g hl => ⟨rfl, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
  refine ⟨h1, h2, fun q be' hq => ?_, h4, h5, h6, h7, h8⟩
  change (l.blockEntities.insert p be) q = some be' at hq
  rw [PosMap.insert_apply] at hq
  split at hq
  · cases hq
    exact hbe
  · exact h3 q be' hq

theorem removeBlockEntityTicker_inv (p : Pos) : InvM m dt dc T (removeBlockEntityTicker p) :=
  InvM.modify fun _ _ hl => ⟨rfl, hl⟩

theorem addBlockEntityTicker_inv (p : Pos) : InvM m dt dc T (addBlockEntityTicker p) := by
  refine InvM.modify (fun l g hl => ⟨?_, ?_⟩) (fun l => ?_)
  · by_cases c1 :
        (l.blockEntityTickers.contains p || l.pendingBlockEntityTickers.contains p) = true
    · have c1' : ((l.shiftR dt dc g).blockEntityTickers.contains p ||
          (l.shiftR dt dc g).pendingBlockEntityTickers.contains p) = true := c1
      rw [ite_pos c1, ite_pos c1']
    · have c1' : ¬((l.shiftR dt dc g).blockEntityTickers.contains p ||
          (l.shiftR dt dc g).pendingBlockEntityTickers.contains p) = true := c1
      rw [ite_neg c1, ite_neg c1']
      by_cases c2 : l.tickingBlockEntities = true
      · have c2' : (l.shiftR dt dc g).tickingBlockEntities = true := c2
        rw [ite_pos c2, ite_pos c2']
        rfl
      · have c2' : ¬(l.shiftR dt dc g).tickingBlockEntities = true := c2
        rw [ite_neg c2, ite_neg c2']
        rfl
  · (repeat' split) <;> exact hl
  · (repeat' split) <;> rfl

attribute [local irreducible] Level.setBlockEntity Level.removeBlockEntityTicker
  Level.addBlockEntityTicker

theorem removeBlockEntity_inv (p : Pos) : InvM m dt dc T (removeBlockEntity p) := by
  have h : InvM m dt dc T (modify (fun l : Level =>
      { l with blockEntities := l.blockEntities.erase p }) : M Unit) := by
    refine InvM.modify fun l g hl => ⟨rfl, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
    refine ⟨h1, h2, fun q be hq => ?_, h4, h5, h6, h7, h8⟩
    change (l.blockEntities.erase p) q = some be at hq
    rw [PosMap.erase_apply] at hq
    split at hq
    · cases hq
    · exact h3 q be hq
  unfold removeBlockEntity
  inv [h, removeBlockEntityTicker_inv p]

theorem getBlockEntity_inv (p : Pos) : InvM m dt dc OptBE (getBlockEntity p) := by
  unfold getBlockEntity
  dsimp only
  refine InvM.bind (peekBlockEntity_inv p) fun o ho => ?_
  split
  · exact InvM.pure ho
  · refine InvM.bind (getBlock_inv p) fun state hstate =>
      InvM.ite (fun _ => InvM.pure rfl) fun _ => ?_
    refine InvM.bind (behaviour_inv hstate) fun b hb => ?_
    split
    · rename_i be heq
      have hbe : beOK be = true := beOK_of_all hb.newBlockEntity heq
      refine InvM.bind (Q := T) (setBlockEntity_inv p hbe) fun _ _ => ?_
      exact InvM.ite
        (fun _ => InvM.bind (Q := T) (addBlockEntityTicker_inv p) fun _ _ => InvM.pure hbe)
        fun _ => InvM.pure hbe
    · exact InvM.pure rfl

attribute [local irreducible] Level.getBlockEntity Level.removeBlockEntity

/-! ### Scheduled ticks, block events, drops -/

theorem scheduleTick_inv (p : Pos) (block : BlockId) (delay : ℕ) (priority : TickPriority) :
    InvM m dt dc T (scheduleTick p block delay priority) := by
  refine InvM.modify (fun l g hl => ⟨?_, ?_⟩) (fun l => ?_)
  · have hs : hasScheduledTick { l.shiftR dt dc g with
        subTickCount := (l.shiftR dt dc g).subTickCount + 1 } p block =
        hasScheduledTick { l with subTickCount := l.subTickCount + 1 } p block :=
      hasScheduledTick_shift l dt dc p block
    simp only [hs]
    cases l
    split
    · simp only [Level.shiftR, Level.withRandom, Level.shift, Level.mk.injEq, true_and, and_true]
      omega
    · simp [Level.shiftR, Level.withRandom, Level.shift, ScheduledTickOf.shift]
      omega
  · dsimp only
    split <;> exact hl
  · dsimp only
    split <;> rfl

attribute [local irreducible] Level.scheduleTick

theorem blockEvent_inv (p : Pos) (block : BlockId) (a b : ℤ) :
    InvM m dt dc T (blockEvent p block a b) := by
  refine InvM.modify (fun l g hl => ⟨?_, ?_⟩) (fun l => ?_)
  · dsimp only
    by_cases c : (l.blockEvents.contains ⟨p, block, a, b⟩) = true
    · have c' : ((l.shiftR dt dc g).blockEvents.contains ⟨p, block, a, b⟩) = true := c
      rw [ite_pos c, ite_pos c']
    · have c' : ¬((l.shiftR dt dc g).blockEvents.contains ⟨p, block, a, b⟩) = true := c
      rw [ite_neg c, ite_neg c']
      rfl
  · dsimp only
    split <;> exact hl
  · dsimp only
    split <;> rfl

attribute [local irreducible] Level.blockEvent

theorem gameEvent_inv (event : String) (p : Pos) (context : GameEventContext) :
    InvM m dt dc T (gameEvent event p context) :=
  fun _ henv => henv.2 event p context

attribute [local irreducible] Level.gameEvent

/-- A reaction that begins by asking the game rule `block_drops`: in a calm level the rule is
off, so what is left to prove is the branch for that. -/
macro "drops_off" : tactic => `(tactic|
  (refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
   have hb : l.blockDrops = false := hl.noDrops
   simp only [hb, Bool.false_eq_true, ↓reduceIte]))

theorem getDrops_inv (state : Block) (p : Pos) (be : Option BlockEntity) :
    InvM m dt dc T (getDrops state p be) := by
  unfold getDrops
  split
  · refine InvM.modifyGet (fun l g hl => ?_) (fun l => ?_)
    · have hb : l.blockDrops = false := hl.noDrops
      have hb' : (l.shiftR dt dc g).blockDrops = false := hb
      simp only [hb, hb', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
      exact ⟨rfl, rfl, ⟨h1, h2, h3, h4, h5, ⟨h6.1, rfl⟩, h7, h8⟩, trivial⟩
    · dsimp only
      split <;> rfl
  · split
    · drops_off
      exact InvM.pure trivial
    · inv [setOverflow_inv]

attribute [local irreducible] Level.getDrops

theorem spawnAfterBreak_inv {state : Block} (hs : allowed state = true) (p : Pos)
    (dropExperience : Bool) : InvM m dt dc T (spawnAfterBreak state p dropExperience) := by
  unfold spawnAfterBreak
  rw [afterBreak_of_allowed hs]
  exact InvM.pure trivial

attribute [local irreducible] Level.spawnAfterBreak

theorem dropResources_inv {state : Block} (hs : allowed state = true) (p : Pos)
    (be : Option BlockEntity) : InvM m dt dc T (dropResources state p be) := by
  unfold dropResources
  refine InvM.bind (getDrops_inv state p be) fun drops _ => ?_
  drops_off
  have hm := InvM.modify_random (m := m) (dt := dt) (dc := dc)
    ((·.nextDouble53.2)^[3 * drops.length])
  inv [spawnAfterBreak_inv hs p true, hm]

attribute [local irreducible] Level.dropResources

/-! ### The neighbour updater -/

theorem enqueueUpdate_inv {u : NeighborUpdate} (hu : UpdOK u) :
    InvM m dt dc T (enqueueUpdate u) := by
  rw [enqueueUpdate_eq]
  refine InvM.modifyGet (fun l g hl => ?_) (fun l => ?_)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
    have hc : (l.shiftR dt dc g).updateCount = l.updateCount := rfl
    dsimp only
    rw [hc]
    by_cases c1 : l.updateCount ≥ maxChainedNeighborUpdates
    · rw [ite_pos c1, ite_pos c1]
      exact ⟨rfl, rfl, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, trivial⟩
    · rw [ite_neg c1, ite_neg c1]
      by_cases c2 : (l.updateCount == 0) = true
      · rw [ite_pos c2, ite_pos c2]
        refine ⟨rfl, rfl, ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩, trivial⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hu
        · exact h7 v hv
      · rw [ite_neg c2, ite_neg c2]
        refine ⟨rfl, rfl, ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, trivial⟩
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact h8 v hv
        · rw [List.mem_singleton.1 hv]
          exact hu
  · dsimp only
    (repeat' split) <;> rfl

attribute [local irreducible] Level.enqueueUpdate

/-- The result of `setBlockInChunk`, if there is one, is an allowed block. -/
@[reducible] def OptOK (o : Option Block) : Prop :=
  match o with
  | some b => allowed b = true
  | none => True

/-- The update with which `runNext` continues, if there is one, only carries allowed blocks. -/
@[reducible] def OptUpdOK (o : Option NeighborUpdate) : Prop :=
  match o with
  | some u => UpdOK u
  | none => True

theorem addAndRun_inv {kick : M Unit} (hk : InvM m dt dc T kick) {u : NeighborUpdate}
    (hu : UpdOK u) : InvM m dt dc T (Core.addAndRun kick u) := by
  unfold Core.addAndRun
  inv [enqueueUpdate_inv hu]

attribute [local irreducible] Level.Core.addAndRun

theorem core_updateNeighborsAtExceptFromFacing_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (p : Pos) (block : BlockId)
    (skip : Option Direction) :
    InvM m dt dc T (Core.updateNeighborsAtExceptFromFacing kick p block skip) :=
  addAndRun_inv hk trivial

theorem core_updateNeighborsAt_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (p : Pos) (block : BlockId) :
    InvM m dt dc T (Core.updateNeighborsAt kick p block) :=
  addAndRun_inv hk trivial

theorem core_neighborChanged_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (p : Pos) (block : BlockId) :
    InvM m dt dc T (Core.neighborChanged kick p block) :=
  addAndRun_inv hk trivial

theorem core_neighborChangedFor_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    {state : Block} (hs : allowed state = true) (p : Pos)
    (block : BlockId) (moved : Bool) :
    InvM m dt dc T (Core.neighborChangedFor kick state p block moved) :=
  addAndRun_inv hk hs

theorem core_neighborShapeChanged_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (dir : Direction) (p q : Pos) {neighborState : Block}
    (hs : allowed neighborState = true) (flags limit : ℕ) :
    InvM m dt dc T (Core.neighborShapeChanged kick dir p q neighborState flags limit) :=
  addAndRun_inv hk hs

attribute [local irreducible] Level.Core.updateNeighborsAtExceptFromFacing
  Level.Core.updateNeighborsAt Level.Core.neighborChanged Level.Core.neighborChangedFor
  Level.Core.neighborShapeChanged

theorem core_updateNeighbourShapes_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    {state : Block} (hs : allowed state = true) (p : Pos)
    (flags limit : ℕ) : InvM m dt dc T (Core.updateNeighbourShapes kick state p flags limit) :=
  InvM.forM fun _ _ => core_neighborShapeChanged_inv hk _ _ _ hs _ _

attribute [local irreducible] Level.Core.updateNeighbourShapes

theorem core_updateNeighbourForOutputSignal_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (p : Pos) (block : BlockId) :
    InvM m dt dc T (Core.updateNeighbourForOutputSignal kick p block) := by
  unfold Core.updateNeighbourForOutputSignal
  refine InvM.forM fun d _ => ?_
  inv [getBlock_inv _, isRedstoneConductorAt_inv _,
    core_neighborChangedFor_inv hk (by assumption) _ _ _]

attribute [local irreducible] Level.Core.updateNeighbourForOutputSignal

theorem setBlockRaw_inv (p : Pos) {state : Block} (hs : allowed state = true) :
    InvM m dt dc T (modify (·.setBlockRaw p state) : M Unit) := by
  refine InvM.modify fun l g hl => ⟨rfl, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
  refine ⟨fun q => ?_, h2, h3, h4, h5, h6, h7, h8⟩
  change allowed ((l.world.set p state).blockAt q) = true
  rw [World.blockAt_set]
  split
  · exact hs
  · exact h1 q

theorem core_setBlockInChunk_inv (p : Pos) {state : Block} (hs : allowed state = true)
    (flags : ℕ) : InvM m dt dc OptOK (Core.setBlockInChunk p state flags) := by
  unfold Core.setBlockInChunk
  dsimp only
  have hm := setBlockRaw_inv (m := m) (dt := dt) (dc := dc) p hs
  repeat' first
    | with_reducible assumption
    | (with_reducible apply InvM.pure; first | exact trivial | assumption)
    | with_reducible exact getBlock_inv _
    | with_reducible exact behaviour_inv (by assumption)
    | with_reducible exact peekBlockEntity_inv _
    | with_reducible exact removeBlockEntity_inv _
    | with_reducible exact addBlockEntityTicker_inv _
    | with_reducible exact removeBlockEntityTicker_inv _
    | exact setBlockEntity_inv _ (beOK_of_all (HooksOK.newBlockEntity (by assumption))
        (by assumption))
    | with_reducible exact lift_onPlace (by assumption)
    | with_reducible exact lift_affectNeighborsAfterRemoval (by assumption)
    | with_reducible exact lift_preRemoveSideEffects (by assumption)
    | (with_reducible apply InvM.bind; on_goal 2 => intro _ _)
    | (with_reducible apply InvM.ite <;> intro _)
    | split

attribute [local irreducible] Level.Core.setBlockInChunk

theorem core_setBlock_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (p : Pos) {state : Block} (hs : allowed state = true)
    (flags limit : ℕ) : InvM m dt dc T (Core.setBlock kick p state flags limit) := by
  unfold Core.setBlock
  rw [Strict.pos_eq, Block.strict_eq]
  inv [core_setBlockInChunk_inv p hs flags, getBlock_inv _, core_updateNeighborsAt_inv hk _ _,
    core_updateNeighbourForOutputSignal_inv hk _ _, behaviour_inv (by assumption),
    behaviour_inv hs, core_updateNeighbourShapes_inv hk hs _ _ _]

attribute [local irreducible] Level.Core.setBlock

theorem core_destroyBlock_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (p : Pos) (drop : Bool) (limit : ℕ) :
    InvM m dt dc T (Core.destroyBlock kick p drop limit) := by
  unfold Core.destroyBlock
  inv [getBlock_inv _, dropResources_inv (by assumption) _ _, peekBlockEntity_inv _,
    core_setBlock_inv hk _ (allowed_fluidBlock (by assumption)) _ _, gameEvent_inv _ _ _]

attribute [local irreducible] Level.Core.destroyBlock

theorem core_removeBlock_inv {kick : M Unit} (hk : InvM m dt dc T kick) (p : Pos) (moved : Bool) :
    InvM m dt dc T (Core.removeBlock kick p moved) := by
  unfold Core.removeBlock
  inv [getBlock_inv _, core_setBlock_inv hk _ (allowed_fluidBlock (by assumption)) _ _]

attribute [local irreducible] Level.Core.removeBlock

theorem core_updateOrDestroy_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (state : Block) {newState : Block}
    (hs : allowed newState = true) (p : Pos) (flags limit : ℕ) :
    InvM m dt dc T (Core.updateOrDestroy kick state newState p flags limit) := by
  unfold Core.updateOrDestroy
  inv [core_destroyBlock_inv hk _ _ _, core_setBlock_inv hk _ hs _ _]

attribute [local irreducible] Level.Core.updateOrDestroy

theorem core_executeShapeUpdate_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    (dir : Direction) (p q : Pos) {neighborState : Block}
    (hs : allowed neighborState = true) (flags limit : ℕ) :
    InvM m dt dc T (Core.executeShapeUpdate kick dir p q neighborState flags limit) := by
  unfold Core.executeShapeUpdate
  simp only [Block.strict_eq]
  inv [getBlock_inv _, behaviour_inv (by assumption),
    core_updateOrDestroy_inv hk _ (by assumption) _ _ _]

attribute [local irreducible] Level.Core.executeShapeUpdate

theorem core_runNext_inv {kick : M Unit} (hk : InvM m dt dc T kick)
    {u : NeighborUpdate} (hu : UpdOK u) :
    InvM m dt dc OptUpdOK (Core.runNext kick u) := by
  cases u with
  | shape dir ns p q flags limit =>
    have hs : allowed ns = true := hu
    simp only [Core.runNext]
    inv [core_executeShapeUpdate_inv hk dir p q hs flags limit]
  | simple p block =>
    simp only [Core.runNext]
    inv [getBlock_inv _, behaviour_inv (by assumption)]
  | full state p block moved =>
    have hs : allowed state = true := hu
    simp only [Core.runNext]
    inv [behaviour_inv hs]
  | multi source block skip idx =>
    simp only [Core.runNext, Strict.pos_eq, Strict.nat_eq]
    inv [getBlock_inv _, behaviour_inv (by assumption)]

attribute [local irreducible] Level.Core.runNext

theorem runUpdatesLoop_inv (fuel : ℕ) : InvM m dt dc T (runUpdatesLoop fuel) := by
  induction fuel with
  | zero =>
    refine InvM.modify fun l g hl => ⟨rfl, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hl
    exact ⟨h1, h2, h3, h4, h5, h6, updOK_nil, updOK_nil⟩
  | succ fuel ih =>
    rw [runUpdatesLoop_succ]
    refine InvM.get_bind fun l g hl hg => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
    have hall : ∀ u ∈ l.updatesAdded ++ l.updateStack, UpdOK u := fun u hu =>
      (List.mem_append.1 hu).elim (h8 u) (h7 u)
    have e1 : (l.shiftR dt dc g).updatesAdded = l.updatesAdded := rfl
    have e2 : (l.shiftR dt dc g).updateStack = l.updateStack := rfl
    rw [e1, e2]
    rcases hlist : l.updatesAdded ++ l.updateStack with _ | ⟨u, rest⟩
    · refine RelM.set (s := { l with updateStack := [], updatesAdded := [], updateCount := 0 })
        g rfl hg ?_
      exact ⟨h1, h2, h3, h4, h5, h6, updOK_nil, updOK_nil⟩
    · rw [hlist] at hall
      have hu : UpdOK u := hall u (List.mem_cons_self ..)
      have hrest : ∀ v ∈ rest, UpdOK v := fun v hv => hall v (List.mem_cons_of_mem _ hv)
      refine RelM.bind (RelM.set
        (s := { l with updateStack := u :: rest, updatesAdded := [] }) g rfl hg
        ⟨h1, h2, h3, h4, h5, h6, hall, updOK_nil⟩) fun _ _ _ => ?_
      change InvM m dt dc T _
      refine InvM.bind (core_runNext_inv setOverflow_inv hu) fun next hnext =>
        InvM.bind (InvM.modify fun l' g' hl' => ⟨rfl, ?_⟩) fun _ _ => ih
      obtain ⟨g1, g2, g3, g4, g5, g6, -, g8⟩ := hl'
      refine ⟨g1, g2, g3, g4, g5, g6, fun v hv => ?_, g8⟩
      rcases List.mem_append.1 hv with hv | hv
      · cases next with
        | none => exact nomatch hv
        | some w =>
          rw [List.mem_singleton.1 hv]
          exact hnext
      · exact hrest v hv

theorem runUpdates_inv : InvM m dt dc T runUpdates := runUpdatesLoop_inv _

attribute [local irreducible] Level.runUpdatesLoop Level.runUpdates

theorem updateNeighborsAt_inv (p : Pos) (block : BlockId) :
    InvM m dt dc T (updateNeighborsAt p block) :=
  core_updateNeighborsAt_inv runUpdates_inv p block

theorem updateNeighborsAtExceptFromFacing_inv (p : Pos) (block : BlockId)
    (skip : Option Direction) :
    InvM m dt dc T (updateNeighborsAtExceptFromFacing p block skip) :=
  core_updateNeighborsAtExceptFromFacing_inv runUpdates_inv p block skip

theorem neighborChanged_inv (p : Pos) (block : BlockId) :
    InvM m dt dc T (Level.neighborChanged p block) :=
  core_neighborChanged_inv runUpdates_inv p block

theorem neighborShapeChanged_inv (dir : Direction) (p q : Pos) {neighborState : Block}
    (hs : allowed neighborState = true) (flags limit : ℕ) :
    InvM m dt dc T
      (Core.neighborShapeChanged runUpdates dir p q neighborState flags limit) :=
  core_neighborShapeChanged_inv runUpdates_inv dir p q hs flags limit

theorem updateNeighbourShapes_inv {state : Block} (hs : allowed state = true) (p : Pos)
    (flags limit : ℕ) : InvM m dt dc T (updateNeighbourShapes state p flags limit) :=
  core_updateNeighbourShapes_inv runUpdates_inv hs p flags limit

theorem setBlock_inv (p : Pos) {state : Block} (hs : allowed state = true) (flags limit : ℕ) :
    InvM m dt dc T (setBlock p state flags limit) :=
  core_setBlock_inv runUpdates_inv p hs flags limit

theorem destroyBlock_inv (p : Pos) (drop : Bool) (limit : ℕ) :
    InvM m dt dc T (destroyBlock p drop limit) :=
  core_destroyBlock_inv runUpdates_inv p drop limit

theorem removeBlock_inv (p : Pos) (moved : Bool) : InvM m dt dc T (removeBlock p moved) :=
  core_removeBlock_inv runUpdates_inv p moved

theorem updateOrDestroy_inv (state : Block) {newState : Block} (hs : allowed newState = true)
    (p : Pos) (flags limit : ℕ) :
    InvM m dt dc T (updateOrDestroy state newState p flags limit) :=
  core_updateOrDestroy_inv runUpdates_inv state hs p flags limit

attribute [local irreducible] Level.updateNeighborsAt Level.updateNeighborsAtExceptFromFacing
  Level.neighborChanged Level.setBlock Level.removeBlock Level.destroyBlock
  Level.updateNeighbourShapes Level.updateOrDestroy


/-! ### Signals -/

/-- The signals that the environment gives the allowed blocks do not depend on the clocks.
This is the part of `EnvOK` that reading a signal needs; redstone dust reads signals in an
environment of its own (`Component.Dust.muted`), which has this property too. -/
def SigOK (dt dc : ℕ) (env : Env) : Prop :=
  ∀ b, allowed b = true →
    (∀ l g p d, (env.block b).signal (l.shiftR dt dc g) p d = (env.block b).signal l p d) ∧
      ∀ l g p d,
        (env.block b).directSignal (l.shiftR dt dc g) p d = (env.block b).directSignal l p d

theorem EnvOK.sigOK {env : Env} (h : EnvOK m dt dc env) : SigOK dt dc env :=
  fun b hb => ⟨(h.1 b hb).signal, (h.1 b hb).directSignal⟩

theorem signalAt_shiftR {env : Env} (henv : SigOK dt dc env) {l : Level} (hl : Calm l)
    (g : JavaRandom) (p : Pos) (d : Direction) :
    (l.shiftR dt dc g).signalAt env p d = l.signalAt env p d := by
  have key : ∀ q d, (env.block (l.blockAt q)).signal (l.shiftR dt dc g) q d =
      (env.block (l.blockAt q)).signal l q d := fun q d => (henv _ (hl.blocks q)).1 l g q d
  have key' : ∀ q d, (env.block (l.blockAt q)).directSignal (l.shiftR dt dc g) q d =
      (env.block (l.blockAt q)).directSignal l q d :=
    fun q d => (henv _ (hl.blocks q)).2 l g q d
  simp only [Level.signalAt, Level.directSignalTo, Level.directSignalAt, Level.blockAt_shiftR,
    Level.isRedstoneConductor_shiftR, key, key']

theorem directSignalAt_shiftR {env : Env} (henv : SigOK dt dc env) {l : Level} (hl : Calm l)
    (g : JavaRandom) (p : Pos) (d : Direction) :
    (l.shiftR dt dc g).directSignalAt env p d = l.directSignalAt env p d :=
  (henv _ (hl.blocks p)).2 l g p d

theorem hasNeighborSignalAt_shiftR {env : Env} (henv : SigOK dt dc env) {l : Level}
    (hl : Calm l) (g : JavaRandom) (p : Pos) :
    (l.shiftR dt dc g).hasNeighborSignalAt env p = l.hasNeighborSignalAt env p := by
  simp only [Level.hasNeighborSignalAt, signalAt_shiftR henv hl]

theorem bestNeighborSignalAt_shiftR {env : Env} (henv : SigOK dt dc env) {l : Level}
    (hl : Calm l) (g : JavaRandom) (p : Pos) :
    (l.shiftR dt dc g).bestNeighborSignalAt env p = l.bestNeighborSignalAt env p := by
  simp only [Level.bestNeighborSignalAt, signalAt_shiftR henv hl]

theorem getSignal_inv (p : Pos) (d : Direction) : InvM m dt dc T (getSignal p d) :=
  fun _ henv _ g hl hg =>
    ⟨⟨(signalAt_shiftR henv.sigOK hl g p d).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

theorem getDirectSignal_inv (p : Pos) (d : Direction) : InvM m dt dc T (getDirectSignal p d) :=
  fun _ henv _ g hl hg =>
    ⟨⟨(directSignalAt_shiftR henv.sigOK hl g p d).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

theorem hasNeighborSignal_inv (p : Pos) : InvM m dt dc T (hasNeighborSignal p) :=
  fun _ henv _ g hl hg =>
    ⟨⟨(hasNeighborSignalAt_shiftR henv.sigOK hl g p).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

theorem getBestNeighborSignal_inv (p : Pos) : InvM m dt dc T (getBestNeighborSignal p) :=
  fun _ henv _ g hl hg =>
    ⟨⟨(bestNeighborSignalAt_shiftR henv.sigOK hl g p).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

attribute [local irreducible] Level.getSignal Level.getDirectSignal Level.hasNeighborSignal
  Level.getBestNeighborSignal

theorem hasSignal_inv (p : Pos) (d : Direction) : InvM m dt dc T (hasSignal p d) := by
  unfold hasSignal
  inv [getSignal_inv _ _]

attribute [local irreducible] Level.hasSignal

/-! ### The behaviours of the allowed blocks -/

/-- The reactions of a behaviour that a game tick of a calm level can reach commute with the
shift, its signals do not depend on the clocks, and the block entity it creates is allowed. -/
structure BehOK (m : Bool) (dt dc : ℕ) (b : Behaviour) : Prop where
  signal : ∀ l g p d, b.signal (l.shiftR dt dc g) p d = b.signal l p d
  directSignal : ∀ l g p d, b.directSignal (l.shiftR dt dc g) p d = b.directSignal l p d
  analogSignal : ∀ l g p d, b.analogSignal (l.shiftR dt dc g) p d = b.analogSignal l p d
  newBlockEntity : b.newBlockEntity.all beOK = true
  neighborChanged : ∀ p s mv, InvM m dt dc T (b.neighborChanged p s mv)
  onPlace : ∀ p o mv, InvM m dt dc T (b.onPlace p o mv)
  affectNeighborsAfterRemoval : ∀ p mv, InvM m dt dc T (b.affectNeighborsAfterRemoval p mv)
  updateShape : ∀ p d q s, allowed s = true →
    InvM m dt dc (fun b => allowed b = true) (b.updateShape p d q s)
  updateIndirectNeighbourShapes : ∀ p f n,
    InvM m dt dc T (b.updateIndirectNeighbourShapes p f n)
  tick : ∀ p, InvM m dt dc T (b.tick p)
  triggerEvent : ∀ p x y, InvM m dt dc T (b.triggerEvent p x y)
  preRemoveSideEffects : ∀ p, InvM m dt dc T (b.preRemoveSideEffects p)
  blockEntityTick : ∀ p, InvM m dt dc T (b.blockEntityTick p)
  useWithoutItem : ∀ p d, InvM m dt dc T (b.useWithoutItem p d)

/-- The behaviour of `BlockBehaviour` itself, for an allowed block. The behaviours of the
components are this one with some reactions replaced, and so are their proofs. -/
theorem behOK_inert {self : Block} (h : allowed self = true) :
    BehOK m dt dc (Behaviour.inert self) where
  signal _ _ _ _ := rfl
  directSignal _ _ _ _ := rfl
  analogSignal _ _ _ _ := rfl
  newBlockEntity := newBlockEntity_of_allowed h
  neighborChanged _ _ _ := InvM.pure trivial
  onPlace _ _ _ := InvM.pure trivial
  affectNeighborsAfterRemoval _ _ := InvM.pure trivial
  updateShape _ _ _ _ _ := InvM.pure h
  updateIndirectNeighbourShapes _ _ _ := InvM.pure trivial
  tick _ := InvM.pure trivial
  triggerEvent _ _ _ := InvM.pure trivial
  preRemoveSideEffects _ := InvM.pure trivial
  blockEntityTick _ := InvM.pure trivial
  useWithoutItem _ _ := InvM.pure trivial

theorem hooksOK_close {b : Behaviour} (hb : BehOK m dt dc b) {env : Env}
    (henv : EnvOK m dt dc env) : HooksOK m dt dc (b.close env) where
  signal := hb.signal
  directSignal := hb.directSignal
  analogSignal := hb.analogSignal
  newBlockEntity := hb.newBlockEntity
  neighborChanged p s mv := hb.neighborChanged p s mv env henv
  onPlace p o mv := hb.onPlace p o mv env henv
  affectNeighborsAfterRemoval p mv := hb.affectNeighborsAfterRemoval p mv env henv
  updateShape p d q s hs := hb.updateShape p d q s hs env henv
  updateIndirectNeighbourShapes p f n := hb.updateIndirectNeighbourShapes p f n env henv
  tick p := hb.tick p env henv
  triggerEvent p x y := hb.triggerEvent p x y env henv
  preRemoveSideEffects p := hb.preRemoveSideEffects p env henv
  blockEntityTick p := hb.blockEntityTick p env henv
  useWithoutItem p d := hb.useWithoutItem p d env henv

theorem hooksOK_exhausted {b : Behaviour} (hb : BehOK m dt dc b) :
    HooksOK m dt dc b.exhausted where
  signal := hb.signal
  directSignal := hb.directSignal
  analogSignal := hb.analogSignal
  newBlockEntity := hb.newBlockEntity
  neighborChanged _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  onPlace _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  affectNeighborsAfterRemoval _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  updateShape _ _ _ _ hs := fun _ g hl hg => ⟨⟨rfl, hs⟩, ⟨g, hg, rfl⟩, hl⟩
  updateIndirectNeighbourShapes _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  tick _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  triggerEvent _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  preRemoveSideEffects _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  blockEntityTick _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  useWithoutItem _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

/-- No allowed block entity listens to vibrations. -/
theorem vibrationData_of_beOK {be : BlockEntity} (h : beOK be = true) :
    Component.Sculk.vibrationData? be = none := by
  cases be <;> first | rfl | exact absurd h Bool.false_ne_true

theorem onGameEvent_inv (event : String) (p : Pos) (context : GameEventContext) :
    InvM m dt dc T (Component.Sculk.onGameEvent event p context) := by
  unfold Component.Sculk.onGameEvent Component.Sculk.onGameEventAt
  refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
  dsimp only
  refine InvM.forM fun q _ => InvM.bind (getBlockEntity_inv q) fun o ho => ?_
  split
  · rename_i be
    have hv : Component.Sculk.vibrationData? be = none := vibrationData_of_beOK ho
    simp only [hv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact InvM.pure trivial
  · exact InvM.pure trivial

/-! ### The game tick -/

theorem tickBlock_inv (t : ScheduledTick) : InvM m dt dc T (tickBlock t) := by
  unfold tickBlock
  inv [getBlock_inv _, behaviour_inv (by assumption)]

theorem tickBlock_shift (t : ScheduledTick) : tickBlock (t.shift dt dc) = tickBlock t := rfl

attribute [local irreducible] Level.tickBlock

theorem forM_map_shift (due : List ScheduledTick) (f : ScheduledTick → M PUnit)
    (hf : ∀ t, f (t.shift dt dc) = f t) :
    (due.map (ScheduledTickOf.shift dt dc)).forM f = due.forM f := by
  induction due with
  | nil => rfl
  | cons t ts ih =>
    change (f (t.shift dt dc) >>= fun _ => (ts.map (ScheduledTickOf.shift dt dc)).forM f) =
      (f t >>= fun _ => ts.forM f)
    rw [hf, ih]

theorem runScheduledTicks_inv : InvM m dt dc T runScheduledTicks := by
  unfold runScheduledTicks
  refine InvM.get_bind fun l g hl hg => ?_
  have hdue : (ScheduledTickOf.dueInOrder (l.shiftR dt dc g).gameTime
      (l.shiftR dt dc g).ticks).take maxScheduledTicksPerTick =
      ((ScheduledTickOf.dueInOrder l.gameTime l.ticks).take maxScheduledTicksPerTick).map
        (ScheduledTickOf.shift dt dc) := by
    rw [Level.gameTime_shiftR, Level.ticks_shiftR, ScheduledTickOf.dueInOrder_shift,
      List.map_take]
  dsimp only
  rw [hdue]
  generalize (ScheduledTickOf.dueInOrder l.gameTime l.ticks).take maxScheduledTicksPerTick = due
  have hfilter : (l.shiftR dt dc g).ticks.filter (fun t =>
      !(due.map (ScheduledTickOf.shift dt dc)).contains t) =
      (l.ticks.filter fun t => !due.contains t).map (ScheduledTickOf.shift dt dc) := by
    rw [Level.ticks_shiftR, List.filter_map]
    congr 2
    funext t
    simp only [Function.comp_apply, ScheduledTickOf.contains_shift]
  refine RelM.bind (S := fun a a' => a = a' ∧ T a) (RelM.set g ?_ hg hl) fun _ _ _ => ?_
  · rw [hfilter]
    rfl
  · rw [forM_map_shift]
    · change InvM m dt dc T _
      refine InvM.bind (Q := T) (InvM.forM fun t _ => ?_) fun _ _ =>
        InvM.modify fun _ _ hl => ⟨rfl, hl⟩
      refine InvM.bind (Q := T) (InvM.modify fun l g hl => ⟨?_, hl⟩) fun _ _ => tickBlock_inv t
      cases l
      simp [Level.shiftR, Level.withRandom, Level.shift]
    · intro t
      rw [tickBlock_shift]

theorem runBlockEventsLoop_inv (fuel : ℕ) : InvM m dt dc T (runBlockEventsLoop fuel) := by
  induction fuel with
  | zero =>
    unfold runBlockEventsLoop
    refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
    inv [setOverflow_inv]
  | succ fuel ih =>
    unfold runBlockEventsLoop
    refine InvM.get_bind fun l g hl hg => ?_
    have e : (l.shiftR dt dc g).blockEvents = l.blockEvents := rfl
    dsimp only
    rw [e]
    rcases l.blockEvents with _ | ⟨e, rest⟩
    · exact InvM.pure trivial
    · refine RelM.bind (S := fun a a' => a = a' ∧ T a)
        (RelM.set (s := { l with blockEvents := rest }) g rfl hg hl) fun _ _ _ => ?_
      change InvM m dt dc T _
      inv [getBlock_inv _, behaviour_inv (by assumption)]

theorem runBlockEvents_inv : InvM m dt dc T runBlockEvents := runBlockEventsLoop_inv _

attribute [local irreducible] Level.runScheduledTicks Level.runBlockEventsLoop
  Level.runBlockEvents

/-- A reaction that leaves calm levels and their shifts as they are. -/
theorem InvM.of_noop {x : M Unit} (h : ∀ env l, Calm l → (x.run env).run l = ((), l))
    (h' : ∀ env l g, Calm l →
      (x.run env).run (l.shiftR dt dc g) = ((), l.shiftR dt dc g)) :
    InvM m dt dc T x := by
  intro env _ l g hl hg
  have e : run (x.run env) l = ((), l) := h env l hl
  have e' : run (x.run env) (l.shiftR dt dc g) = ((), l.shiftR dt dc g) := h' env l g hl
  rw [e, e']
  exact ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

theorem runFluidTicks_inv : InvM m dt dc T runFluidTicks :=
  InvM.of_noop (fun env l hl => runFluidTicks_of_empty env l hl.noFluidTicks hl.noFluidTicksToRun)
    fun env l g hl => runFluidTicks_of_empty env _
      (show l.fluidTicks.map _ = [] by rw [hl.noFluidTicks]; rfl)
      (show l.fluidTicksToRun.map _ = [] by rw [hl.noFluidTicksToRun]; rfl)

theorem tickChunks_inv : InvM m dt dc T tickChunks :=
  InvM.of_noop (fun env l hl => tickChunks_of_speed_zero env l hl.noRandomTicks)
    fun env _ _ hl => tickChunks_of_speed_zero env _ hl.noRandomTicks

theorem tickEntities_inv : InvM m dt dc T tickEntities := by
  unfold tickEntities
  refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
  dsimp only
  rw [hl.noEntities]
  exact InvM.pure trivial

theorem tickBlockEntities_inv : InvM m dt dc T tickBlockEntities := by
  unfold tickBlockEntities
  refine InvM.bind (Q := T) (InvM.modify fun l g hl => ⟨rfl, hl⟩) fun _ _ =>
    InvM.get_bind' (R := T) fun l g hl => ⟨rfl, ?_⟩
  dsimp only
  refine InvM.bind (Q := T) (InvM.forM fun p _ => ?_) fun _ _ =>
    InvM.modify fun _ _ hl => ⟨rfl, hl⟩
  refine InvM.get_bind' (R := T) fun l g hl => ⟨rfl, ?_⟩
  refine InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.bind (Q := T) (InvM.modify fun _ _ hl => ⟨rfl, hl⟩) fun _ _ => ?_
  inv [getBlock_inv _, behaviour_inv (by assumption)]

attribute [local irreducible] Level.runFluidTicks Level.tickChunks Level.tickEntities
  Level.tickBlockEntities

theorem tickStart_inv : InvM m dt dc T (modify fun l : Level => { l with
    gameTime := l.gameTime + 1
    handlingTick := true
    dayTime := if l.advanceTime then l.dayTime + 1 else l.dayTime
    lightWorld := l.world } : M Unit) := by
  refine InvM.modify fun l g hl => ⟨?_, hl⟩
  cases l
  simp only [Level.shiftR, Level.withRandom, Level.shift, Level.mk.injEq, true_and, and_true]
  refine ⟨by omega, ?_⟩
  split <;> omega

theorem tickMiddle_inv : InvM m dt dc T (modify fun l : Level =>
    { l with handlingTick := false, tickedBlockEntities := [] } : M Unit) :=
  InvM.modify fun _ _ hl => ⟨rfl, hl⟩

theorem tick_inv : InvM m dt dc T Level.tick := by
  unfold Level.tick
  inv [tickStart_inv, tickMiddle_inv, runScheduledTicks_inv, runFluidTicks_inv, tickChunks_inv,
    runBlockEvents_inv, tickEntities_inv, tickBlockEntities_inv]

/-! ### Inputs -/

theorem useWithoutItem_inv (p : Pos) (face : Direction) :
    InvM m dt dc T (Level.useWithoutItem p face) := by
  unfold Level.useWithoutItem Level.otherMenuGuard
  inv [getBlock_inv _, setOverflow_inv, behaviour_inv (by assumption)]

/-- The inputs for which the commutation is proved: a player uses a block with an empty hand,
an allowed block is set, a block is destroyed. Using an item, and adding or removing an entity,
are not among them. -/
def inputOK : Input → Bool
  | .use _ _ => true
  | .set _ b _ => allowed b
  | .destroy _ _ => true
  | _ => false

theorem apply_inv {i : Input} (h : inputOK i = true) : InvM m dt dc T i.apply := by
  cases i
  case use p face => exact InvM.discard (useWithoutItem_inv p face)
  case set p b flags => exact InvM.discard (setBlock_inv p h flags _)
  case destroy p drop => exact InvM.discard (destroyBlock_inv p drop _)
  all_goals exact absurd h Bool.false_ne_true

end Mechanics

end ShiftInvariant

end Redstone
