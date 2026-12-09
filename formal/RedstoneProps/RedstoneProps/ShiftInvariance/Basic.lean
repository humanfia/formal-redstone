import RedstoneProps.QuiescentLevelStaysForever
import RedstoneProps.QuiescentLevelStaysForever.Axioms

/-!
# A game tick commutes with the time shift: the framework

The first part of the proof that `formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean` states:
the class of levels, the predicates that say that a reaction commutes with the time shift, the rules
by which they are combined, and the proof for everything a game tick does that is not the
reaction of one particular block (`formal/Redstone/Redstone/Mechanics/Update`, `Power` and `Tick`).
The reactions of the blocks are in the other files of this directory, one file per component, and
the theorem is in `formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`. That file says what is
proved and what is left out; this one says how.

## The kinds

Everything here is stated for *kinds* `K : ShiftInvariant.Kinds`: for every position, whether
it holds a container (a hopper, a chest, a barrel, a dropper, a dispenser) and of which kind,
and whether the level may have pistons. `Joint K l` is the class of levels with these
containers at these positions, each with its block entity, and allowed blocks everywhere else.
The kinds do not change along a run, and that is what protects the containers: a block that
is no container is only ever written to a position without a container (`At K none p`, which
every lemma about writing a block or reading a block entity asks for and every reaction of
such a block is given), a block that is read fits its position (`Is K p b`), and the
reactions of a block are proved for the positions of its kind (`HooksOK K m dt dc k`). A
container that was written over would drop its contents as entities, and a level with an
entity is in no class. Without containers (`Kinds.none`) all of this is vacuous, and the class
is `Calm` of `formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`.

## The two levels that are compared

`Level.shiftR l dt dc g` is `l.shiftStamped dt dc`, the time shift that also moves the game
time every hopper records, with the state `g` of the level's random number generator. On a
level without a hopper it is `l.shift dt dc` with that state. Every statement compares a reaction on a level `l` with the same reaction on
`l.shiftR dt dc g`, in one of two modes, given by the Boolean `m` that every predicate carries:

* `m = false`, *exact*: `g` is the generator of `l`, so the second level is
  `l.shiftStamped dt dc`,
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

* `Inv K m dt dc Q x` says that the state transformer `x` commutes with the shift on the
  levels of the class, keeps them in it, and returns the same result on both sides, which
  satisfies `Q`.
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

/-- The level `l.shiftStamped dt dc` with the state `g` of the random number generator: the
level the lemmas of `formal/RedstoneProps/RedstoneProps/ShiftInvariance` compare `l` with. -/
def shiftR (l : Level) (dt dc : ℕ) (g : JavaRandom) : Level :=
  (l.shiftStamped dt dc).withRandom g

variable (g : JavaRandom)

/-- With the generator of the level itself, `shiftR` is `shiftStamped`. -/
theorem shiftR_random : l.shiftR dt dc l.random = l.shiftStamped dt dc := rfl

theorem shiftR_withRandom (g' : JavaRandom) :
    (l.shiftR dt dc g).withRandom g' = l.shiftR dt dc g' := rfl

@[simp] theorem random_shiftR : (l.shiftR dt dc g).random = g := rfl
@[simp] theorem blockAt_shiftR : (l.shiftR dt dc g).blockAt = l.blockAt := rfl
@[simp] theorem world_shiftR : (l.shiftR dt dc g).world = l.world := rfl
theorem blockEntities_shiftR :
    (l.shiftR dt dc g).blockEntities = l.blockEntities.map (BlockEntity.shiftStamp dt) := rfl
@[simp] theorem blockEntities_shiftR_apply (p : Pos) :
    (l.shiftR dt dc g).blockEntities p = (l.blockEntities p).map (BlockEntity.shiftStamp dt) :=
  PosMap.map_apply _ _ _

/-- Changing the block entities and shifting, in either order. -/
theorem shiftR_setBE (bes : PosMap BlockEntity) :
    ({ l with blockEntities := bes } : Level).shiftR dt dc g =
      { l.shiftR dt dc g with blockEntities := bes.map (BlockEntity.shiftStamp dt) } := rfl
@[simp] theorem overflow_shiftR : (l.shiftR dt dc g).overflow = l.overflow := rfl
@[simp] theorem entities_shiftR : (l.shiftR dt dc g).entities = l.entities := rfl
@[simp] theorem updateStack_shiftR : (l.shiftR dt dc g).updateStack = l.updateStack := rfl
@[simp] theorem updatesAdded_shiftR : (l.shiftR dt dc g).updatesAdded = l.updatesAdded := rfl
@[simp] theorem blockEvents_shiftR : (l.shiftR dt dc g).blockEvents = l.blockEvents := rfl
@[simp] theorem blockDrops_shiftR : (l.shiftR dt dc g).blockDrops = l.blockDrops := rfl
/-- What a block supports is read off the block, and for a shulker box or a moving block off
its block entity, never off the time stamp of a hopper. -/
@[simp] theorem supportAttrs_shiftR : (l.shiftR dt dc g).supportAttrs = l.supportAttrs := by
  funext p
  unfold Level.supportAttrs
  rw [blockEntities_shiftR_apply, blockAt_shiftR]
  cases l.blockEntities p with
  | none => rfl
  | some be =>
    cases be with
    | hopper h =>
      generalize l.blockAt p = b
      cases b <;> rfl
    | _ => rfl
@[simp] theorem isRedstoneConductor_shiftR :
    (l.shiftR dt dc g).isRedstoneConductor = l.isRedstoneConductor := by
  funext p
  unfold Level.isRedstoneConductor
  rw [supportAttrs_shiftR, blockAt_shiftR]
theorem supportAttrs_shiftR_apply (p : Pos) :
    (l.shiftR dt dc g).supportAttrs p = l.supportAttrs p :=
  congrFun (supportAttrs_shiftR l dt dc g) p
theorem isRedstoneConductor_shiftR_apply (p : Pos) :
    (l.shiftR dt dc g).isRedstoneConductor p = l.isRedstoneConductor p :=
  congrFun (isRedstoneConductor_shiftR l dt dc g) p
theorem blockAt_shiftR_apply (p : Pos) : (l.shiftR dt dc g).blockAt p = l.blockAt p := rfl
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

namespace Stamped

/-- The kind of container a block is, for the containers of the levels with hoppers. -/
def kindOf : Block → Option BlockId
  | .hopper _ => some .hopper
  | .chest _ => some .chest
  | .barrel _ => some .barrel
  | .dropper _ => some .dropper
  | .dispenser _ => some .dispenser
  | _ => none

/-- The kind of container a block entity belongs to. -/
def beKind : BlockEntity → Option BlockId
  | .hopper _ => some .hopper
  | .chest _ => some .chest
  | .barrel _ => some .barrel
  | .dropper _ => some .dropper
  | .dispenser _ => some .dispenser
  | _ => none

end Stamped

open Stamped (kindOf beKind)

/-- What is fixed about a level of the class: where its containers are and of which kind
(`kind`; `none` for a position without a container), and whether it may have pistons. A level
with pistons has no container: a piston writes blocks to positions it computes, and that those
are never the positions of containers is not proved. -/
structure Kinds where
  /-- The kind of the container at a position, if there is one. -/
  kind : Pos → Option BlockId
  /-- Pistons are allowed. -/
  pistons : Bool
  /-- With pistons there is no container. -/
  solid : pistons = true → ∀ q, kind q = none

/-- No containers; pistons allowed. The levels of class `Calm`. -/
def Kinds.none : Kinds := ⟨fun _ => .none, true, fun _ _ => rfl⟩

/-- The blocks that are not containers of the levels for which the commutation is proved.
Without properties: the blocks of `plainOK`. With properties and the behaviour of
`BlockBehaviour` itself: logs and the other pillars, glazed terracotta, the hay bale. The
components: the repeater, the redstone torch on the floor or on a wall, redstone dust, the
comparator, the observer, the redstone lamp, the lever, the buttons, the copper bulbs, the note
block, and, if `K` has pistons, the pistons: the base (sticky or not), the head and the moving
block. -/
def allowed (K : Kinds) : Block → Bool
  | .plain i => plainOK i
  | .rotatedPillar _ _ | .glazedTerracotta _ _ | .hay _ => true
  | .repeater _ | .redstoneTorch _ | .redstoneWallTorch _ => true
  | .redstoneWire _ | .comparator _ | .observer _ | .redstoneLamp _ | .lever _ => true
  | .button _ _ | .copperBulb _ _ | .weatheringCopperBulb _ _ | .note _ => true
  | .pistonBase _ _ | .pistonHead _ | .movingPiston _ => K.pistons
  | _ => false

variable {K : Kinds}

theorem allowed_air : allowed K .AIR = true := rfl

/-- An allowed block holds no fluid, so that what is left when it is removed is air. -/
theorem fluidBlock_of_allowed {b : Block} (h : allowed K b = true) : b.fluidBlock = .AIR := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl
    | (rename_i i; cases i <;> first | exact absurd h Bool.false_ne_true | rfl)

theorem allowed_fluidBlock {b : Block} (h : allowed K b = true) :
    allowed K b.fluidBlock = true := by
  rw [fluidBlock_of_allowed h]
  rfl

/-- An allowed block releases nothing besides its loot when it breaks: no experience and no
silverfish. -/
theorem afterBreak_of_allowed {b : Block} (h : allowed K b = true) :
    Entity.Tnt.afterBreak b.id = .nothing := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl
    | (rename_i i; cases i <;> first | exact absurd h Bool.false_ne_true | rfl)
    | (rename_i i _; cases i <;> rfl)

/-- An allowed block has no water in it to lose. -/
theorem clearWaterlogged_of_allowed {b : Block} (h : allowed K b = true) :
    b.clearWaterlogged = b := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl

/-- An allowed block is no container. -/
theorem kindOf_of_allowed {b : Block} (h : allowed K b = true) : kindOf b = none := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl

/-- Two containers of the same kind are the same block, in two states. -/
theorem id_eq_of_kindOf {a b : Block} {k : BlockId} (ha : kindOf a = some k)
    (hb : kindOf b = some k) : a.id = b.id := by
  cases a <;> first
    | (cases ha <;> done)
    | (cases b <;> first
        | rfl
        | (cases hb <;> done)
        | (cases ha; cases hb <;> done))

/-- The block entities of the positions without a container: that of a comparator, and that of
a block a piston is moving, if the block it moves is allowed. -/
def beOK (K : Kinds) : BlockEntity → Bool
  | .comparator _ => true
  | .piston d => allowed K d.movedState
  | _ => false

/-- Such a block entity has no time stamp. -/
theorem shiftStamp_of_beOK {be : BlockEntity} (h : beOK K be = true) (dt : ℕ) :
    BlockEntity.shiftStamp dt be = be := by
  cases be <;> first
    | rfl
    | exact absurd h Bool.false_ne_true

/-- Every block of the list is allowed. -/
@[reducible] def AllOK (K : Kinds) (bs : List Block) : Prop := ∀ b ∈ bs, allowed K b = true

theorem allOK_nil : AllOK K [] := fun _ h => nomatch h

theorem allOK_snoc {bs : List Block} {b : Block} (h : AllOK K bs) (hb : allowed K b = true) :
    AllOK K (bs ++ [b]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]
    exact hb

theorem beOK_of_all {o : Option BlockEntity} (h : o.all (beOK K) = true) {be : BlockEntity}
    (heq : o = some be) : beOK K be = true := by
  subst heq
  exact h

/-- The block entity the game creates for an allowed block, if it creates one, is allowed. -/
theorem newBlockEntity_of_allowed {b : Block} (h : allowed K b = true) :
    (BlockEntity.new? b.id).all (beOK K) = true := by
  cases b <;> first
    | exact absurd h Bool.false_ne_true
    | rfl
    | (rename_i i; cases i <;> first | exact absurd h Bool.false_ne_true | rfl)
    | (rename_i i _; cases i <;> rfl)

/-- The block holds no water: a chest is not waterlogged. A waterlogged chest schedules a
fluid tick when a neighbour changes, and the levels of the class have none. -/
def waterFree : Block → Bool
  | .chest s => !s.waterlogged
  | _ => true

/-- A block that may be in a level of the class: a container that holds no water, or an
allowed block. -/
structure Good (K : Kinds) (b : Block) : Prop where
  ok : kindOf b = none → allowed K b = true
  dry : waterFree b = true

theorem Good.of_allowed {b : Block} (h : allowed K b = true) : Good K b :=
  ⟨fun _ => h, by
    cases b <;> first
      | rfl
      | exact absurd h Bool.false_ne_true⟩

/-- The position `p` holds a container of the kind `k`, or none if `k` is `none`. A reaction of
a block is proved for the positions that fit the block (`HooksOK`); this is how a block that is
not a container is kept from being written over one. -/
class At (K : Kinds) (k : Option BlockId) (p : Pos) : Prop where
  out : k = K.kind p

/-- The block `b` fits the position `p`: it is of the kind of that position, and allowed if it
is no container. -/
class Is (K : Kinds) (p : Pos) (b : Block) : Prop where
  kind : kindOf b = K.kind p
  good : Good K b

instance Is.at {p : Pos} {b : Block} [h : Is K p b] : At K (kindOf b) p := ⟨h.kind⟩

/-- With pistons, no position holds a container. -/
theorem At.of_pistons (h : K.pistons = true) (q : Pos) : At K none q := ⟨(K.solid h q).symm⟩

theorem Is.allowed {p : Pos} {b : Block} (h : Is K p b) [hp : At K none p] :
    ShiftInvariant.allowed K b = true :=
  h.good.ok (h.kind.trans hp.out.symm)

theorem Is.of_allowed {p : Pos} {b : Block} (h : ShiftInvariant.allowed K b = true)
    [hp : At K none p] :
    Is K p b :=
  ⟨(kindOf_of_allowed h).trans hp.out, Good.of_allowed h⟩

theorem Is.good' {p : Pos} {b : Block} (h : Is K p b) : Good K b := h.good

theorem Is.at_none {p : Pos} {b : Block} (h : Is K p b) (hb : kindOf b = none) : At K none p :=
  ⟨hb.symm.trans h.kind⟩

/-- A neighbour update that only carries blocks of the class, and whose block, if it is told
as it was when the update was sent, fits its position. -/
@[reducible] def UpdOK (K : Kinds) : NeighborUpdate → Prop
  | .shape _ neighborState _ _ _ _ => Good K neighborState
  | .full state p _ _ => Is K p state
  | _ => True

/-- The block entity at `p`, if there is one, is what the position asks for: at a position
without a container an allowed block entity or none, at the position of a container the block
entity of a container of that kind. -/
def BEat (K : Kinds) (p : Pos) (o : Option BlockEntity) : Prop :=
  (K.kind p = none → o.all (beOK K) = true) ∧
    ∀ k, K.kind p = some k → ∃ be, o = some be ∧ beKind be = some k

theorem BEat.all {p : Pos} {o : Option BlockEntity} (h : BEat K p o) [hp : At K none p] :
    o.all (beOK K) = true := h.1 hp.out.symm

/-- The levels for which the commutation is proved, for the kinds `K`: every block fits its
position, every container has its block entity and every other block entity is allowed, and
the level has no entity, no scheduled fluid tick, no random ticks, and the game rule
`block_drops` off. With the rule on, a repeater that loses the block below it becomes an item
entity, and the level after that is not in the class. -/
def Joint (K : Kinds) (l : Level) : Prop :=
  (∀ p, Is K p (l.blockAt p)) ∧ l.entities = [] ∧
    (∀ p, BEat K p (l.blockEntities p)) ∧
    l.fluidTicks = [] ∧ l.fluidTicksToRun = [] ∧
    (l.randomTickSpeed = 0 ∧ l.blockDrops = false) ∧ (∀ u ∈ l.updateStack, UpdOK K u) ∧
    ∀ u ∈ l.updatesAdded, UpdOK K u

namespace Joint

variable {l : Level} (h : Joint K l)

include h

theorem blocks (p : Pos) : Is K p (l.blockAt p) := h.1 p
theorem noEntities : l.entities = [] := h.2.1
theorem bes (p : Pos) : BEat K p (l.blockEntities p) := h.2.2.1 p
theorem noFluidTicks : l.fluidTicks = [] := h.2.2.2.1
theorem noFluidTicksToRun : l.fluidTicksToRun = [] := h.2.2.2.2.1
theorem noRandomTicks : l.randomTickSpeed = 0 := h.2.2.2.2.2.1.1
theorem noDrops : l.blockDrops = false := h.2.2.2.2.2.1.2

end Joint


theorem updOK_nil : ∀ u ∈ ([] : List NeighborUpdate), UpdOK K u := fun _ h => nomatch h

/-- What a state transformer does to a level, as a pair. -/
def run {α : Type} (x : StateM Level α) (l : Level) : α × Level := x l

/-- The postcondition that holds of everything. -/
abbrev T {α : Type} : α → Prop := fun _ => True

/-- The block entity that was read, if there was one, is allowed. -/
@[reducible] def OptBE (K : Kinds) (o : Option BlockEntity) : Prop := o.all (beOK K) = true

section Framework

variable (K) (m : Bool) (dt dc : ℕ)

/-- `x` on a calm level `l` and `x'` on the level `l.shiftR dt dc g` (with `g` the generator
of `l` if `m` is false): the results are related by `S`, the level after `x'` is the level
after `x`, shifted, with some state of the generator (its own if `m` is false), and the level
after `x` is calm. -/
def Rel {α : Type} (S : α → α → Prop) (x x' : StateM Level α) : Prop :=
  ∀ l g, Joint K l → (m = false → g = l.random) →
    S (run x l).1 (run x' (l.shiftR dt dc g)).1 ∧
      (∃ g', (m = false → g' = (run x l).2.random) ∧
        (run x' (l.shiftR dt dc g)).2 = (run x l).2.shiftR dt dc g') ∧
      Joint K (run x l).2

/-- `x` commutes with the shift on calm levels, keeps them calm, gives the same result on the
level and on the shifted level, and the result satisfies `Q`. -/
def Inv {α : Type} (Q : α → Prop) (x : StateM Level α) : Prop :=
  Rel K m dt dc (fun a a' => a = a' ∧ Q a) x x

/-- The reactions of a closed behaviour that a game tick of a level of the class can reach
commute with the shift at the positions of the kind `k`, its signals do not depend on the
clocks, and the block entity it creates, if the block is no container, is allowed. The
reaction that drops the contents of a container that is removed is not asked for: no
container of the class is ever removed. -/
structure HooksOK (k : Option BlockId) (B : BehaviourOf (StateM Level)) : Prop where
  signal : ∀ l g p d, At K k p → B.signal (l.shiftR dt dc g) p d = B.signal l p d
  directSignal : ∀ l g p d, At K k p →
    B.directSignal (l.shiftR dt dc g) p d = B.directSignal l p d
  analogSignal : ∀ l g p d, At K k p →
    B.analogSignal (l.shiftR dt dc g) p d = B.analogSignal l p d
  newBlockEntity : k = none → B.newBlockEntity.all (beOK K) = true
  neighborChanged : ∀ p b mv, At K k p → Inv K m dt dc T (B.neighborChanged p b mv)
  onPlace : ∀ p o mv, At K k p → Inv K m dt dc T (B.onPlace p o mv)
  affectNeighborsAfterRemoval : ∀ p mv, At K k p →
    Inv K m dt dc T (B.affectNeighborsAfterRemoval p mv)
  updateShape : ∀ p d q s, Good K s → At K k p →
    Inv K m dt dc (fun b => Is K p b) (B.updateShape p d q s)
  updateIndirectNeighbourShapes : ∀ p f n, At K k p →
    Inv K m dt dc T (B.updateIndirectNeighbourShapes p f n)
  tick : ∀ p, At K k p → Inv K m dt dc T (B.tick p)
  triggerEvent : ∀ p a b, At K k p → Inv K m dt dc T (B.triggerEvent p a b)
  preRemoveSideEffects : k = none → ∀ p, At K k p → Inv K m dt dc T (B.preRemoveSideEffects p)
  blockEntityTick : ∀ p, At K k p → Inv K m dt dc T (B.blockEntityTick p)
  useWithoutItem : k = none → ∀ p d, At K k p → Inv K m dt dc T (B.useWithoutItem p d)

/-- The environment gives every block of the class a behaviour whose reactions commute with
the shift, and its game events do too. -/
def EnvOK (env : Env) : Prop :=
  (∀ b, Good K b → HooksOK K m dt dc (kindOf b) (env.block b)) ∧
    ∀ n p c, Inv K m dt dc T (env.gameEvent n p c)

/-- `Rel` for reactions, in every good environment. -/
def RelM {α : Type} (S : α → α → Prop) (x x' : M α) : Prop :=
  ∀ env, EnvOK K m dt dc env → Rel K m dt dc S (x.run env) (x'.run env)

/-- `Inv` for reactions, in every good environment. -/
def InvM {α : Type} (Q : α → Prop) (x : M α) : Prop :=
  RelM K m dt dc (fun a a' => a = a' ∧ Q a) x x

end Framework

section Combinators

variable {m : Bool} {dt dc : ℕ} {α β : Type}

theorem Rel.bind {S : α → α → Prop} {S' : β → β → Prop} {x x' : StateM Level α}
    {f f' : α → StateM Level β} (hx : Rel K m dt dc S x x')
    (hf : ∀ a a', S a a' → Rel K m dt dc S' (f a) (f' a')) :
    Rel K m dt dc S' (x >>= f) (x' >>= f') := by
  intro l g hl hg
  obtain ⟨h1, ⟨g', hg', h2⟩, h3⟩ := hx l g hl hg
  have e : ∀ (y : StateM Level α) (k : α → StateM Level β) s,
      run (y >>= k) s = run (k (run y s).1) (run y s).2 := fun _ _ _ => rfl
  rw [e, e, h2]
  exact hf _ _ h1 _ g' h3 hg'

theorem RelM.bind {S : α → α → Prop} {S' : β → β → Prop} {x x' : M α} {f f' : α → M β}
    (hx : RelM K m dt dc S x x') (hf : ∀ a a', S a a' → RelM K m dt dc S' (f a) (f' a')) :
    RelM K m dt dc S' (x >>= f) (x' >>= f') :=
  fun env henv => Rel.bind (hx env henv) fun a a' h => hf a a' h env henv

theorem InvM.bind {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvM K m dt dc Q x) (hf : ∀ a, Q a → InvM K m dt dc R (f a)) :
    InvM K m dt dc R (x >>= f) :=
  RelM.bind hx (by rintro a _ ⟨rfl, ha⟩; exact hf a ha)

theorem InvM.pure {Q : α → Prop} {a : α} (h : Q a) : InvM K m dt dc Q (pure a : M α) :=
  fun _ _ _ g hl hg => ⟨⟨rfl, h⟩, ⟨g, hg, rfl⟩, hl⟩

theorem InvM.mono {Q R : α → Prop} {x : M α} (h : ∀ a, Q a → R a) (hx : InvM K m dt dc Q x) :
    InvM K m dt dc R x :=
  fun env henv l g hl hg => ⟨⟨(hx env henv l g hl hg).1.1, h _ (hx env henv l g hl hg).1.2⟩,
    (hx env henv l g hl hg).2⟩

theorem InvM.discard {Q : α → Prop} {x : M α} (hx : InvM K m dt dc Q x) :
    InvM K m dt dc T (discard x) :=
  fun env henv l g hl hg => ⟨⟨rfl, trivial⟩, (hx env henv l g hl hg).2.1,
    (hx env henv l g hl hg).2.2⟩

/-- A reaction that begins by reading the level. -/
theorem InvM.get_bind {R : β → Prop} {f : Level → M β}
    (h : ∀ l g, Joint K l → (m = false → g = l.random) →
      RelM K m dt dc (fun a a' => a = a' ∧ R a) (f l) (f (l.shiftR dt dc g))) :
    InvM K m dt dc R (get >>= f) :=
  fun env henv l g hl hg => h l g hl hg env henv l g hl hg

/-- A reaction that begins by reading the environment. -/
theorem InvM.read_bind {R : β → Prop} {f : Env → M β}
    (h : ∀ env, EnvOK K m dt dc env → InvM K m dt dc R (f env)) :
    InvM K m dt dc R (read >>= f) :=
  fun env henv => h env henv env henv

theorem InvM.modify {f : Level → Level}
    (h : ∀ l g, Joint K l → f (l.shiftR dt dc g) = (f l).shiftR dt dc g ∧ Joint K (f l))
    (hr : ∀ l, (f l).random = l.random := by intro _; rfl) :
    InvM K m dt dc T (modify f : M Unit) :=
  fun _ _ l g hl hg => ⟨⟨rfl, trivial⟩,
    ⟨g, fun hm => (hg hm).trans (hr l).symm, (h l g hl).1⟩, (h l g hl).2⟩

/-- A change of the state of the random number generator that does not look at anything
else. -/
theorem InvM.modify_random (φ : JavaRandom → JavaRandom) :
    InvM K m dt dc T (_root_.modify (fun l : Level => { l with random := φ l.random }) : M Unit) :=
  fun _ _ _ g hl hg => ⟨⟨rfl, trivial⟩,
    ⟨φ g, fun hm => congrArg φ (hg hm), rfl⟩, hl⟩

theorem InvM.modifyGet {Q : α → Prop} {f : Level → α × Level}
    (h : ∀ l g, Joint K l → (f l).1 = (f (l.shiftR dt dc g)).1 ∧
      (f (l.shiftR dt dc g)).2 = (f l).2.shiftR dt dc g ∧ Joint K (f l).2 ∧ Q (f l).1)
    (hr : ∀ l, (f l).2.random = l.random := by intro _; rfl) :
    InvM K m dt dc Q (modifyGet f : M α) :=
  fun _ _ l g hl hg => ⟨⟨(h l g hl).1, (h l g hl).2.2.2⟩,
    ⟨g, fun hm => (hg hm).trans (hr l).symm, (h l g hl).2.1⟩, (h l g hl).2.2.1⟩

theorem RelM.set {s s' : Level} (g' : JavaRandom) (h : s' = s.shiftR dt dc g')
    (hg' : m = false → g' = s.random) (hs : Joint K s) :
    RelM K m dt dc (fun a a' => a = a' ∧ T a) (set s : M PUnit) (set s') :=
  fun _ _ _ _ _ _ => ⟨⟨rfl, trivial⟩, ⟨g', hg', h⟩, hs⟩

theorem InvM.forM {l : List α} {f : α → M PUnit} (h : ∀ a ∈ l, InvM K m dt dc T (f a)) :
    InvM K m dt dc T (l.forM f) := by
  induction l with
  | nil => exact InvM.pure trivial
  | cons a l ih =>
    change InvM K m dt dc T (f a >>= fun _ => l.forM f)
    exact InvM.bind (h a (List.mem_cons_self ..)) fun _ _ =>
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The state a step of a loop hands on, whether the loop goes on or stops. -/
def stepValue {β : Type} : ForInStep β → β
  | .done b => b
  | .yield b => b

/-- A `for` loop over a list whose every step keeps the property `Q` of the loop's state. -/
theorem InvM.forIn {Q : β → Prop} {l : List α} {f : α → β → M (ForInStep β)} {init : β}
    (hinit : Q init) (h : ∀ a ∈ l, ∀ b, Q b → InvM K m dt dc (fun r => Q (stepValue r)) (f a b)) :
    InvM K m dt dc Q (forIn l init f) := by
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
    (hinit : Q init) (h : ∀ a ∈ l, ∀ b, Q b → InvM K m dt dc Q (f b a)) :
    InvM K m dt dc Q (l.foldlM f init) := by
  induction l generalizing init with
  | nil => exact InvM.pure hinit
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact InvM.bind (h a (List.mem_cons_self ..) init hinit) fun b hb =>
      ih hb fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- A map over a list: every result has the property `Q` of the results of the steps. -/
theorem InvM.mapM {Q : β → Prop} {l : List α} {f : α → M β}
    (h : ∀ a ∈ l, InvM K m dt dc Q (f a)) :
    InvM K m dt dc (fun bs => ∀ b ∈ bs, Q b) (l.mapM f) := by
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
theorem InvM.lift {Q : α → Prop} {x : StateM Level α} (h : Inv K m dt dc Q x) :
    InvM K m dt dc Q (monadLift x : M α) :=
  fun _ _ => h

/-- A reaction that begins by reading the level, when what follows reads nothing that the
shift changes. -/
theorem InvM.get_bind' {β : Type} {R : β → Prop} {f : Level → M β}
    (h : ∀ l g, Joint K l → f (l.shiftR dt dc g) = f l ∧ InvM K m dt dc R (f l)) :
    InvM K m dt dc R (get >>= f) :=
  InvM.get_bind fun l g hl _ => by rw [(h l g hl).1]; exact (h l g hl).2

theorem InvM.ite {Q : α → Prop} {c : Prop} [Decidable c] {x y : M α}
    (hx : c → InvM K m dt dc Q x) (hy : ¬c → InvM K m dt dc Q y) :
    InvM K m dt dc Q (if c then x else y) := by
  by_cases hc : c
  · rw [ite_pos hc]
    exact hx hc
  · rw [ite_neg hc]
    exact hy hc

/-- A reaction whose result differs on the two sides by `σ`, followed by one that gives the
same reaction for `a` and for `σ a`. -/
theorem InvM.bind_rel {β : Type} {σ : α → α} {Q : α → Prop} {R : β → Prop} {x : M α}
    {f : α → M β} (hx : RelM K m dt dc (fun a a' => a' = σ a ∧ Q a) x x)
    (hσ : ∀ a, Q a → f (σ a) = f a) (hf : ∀ a, Q a → InvM K m dt dc R (f a)) :
    InvM K m dt dc R (x >>= f) :=
  RelM.bind hx (by rintro a _ ⟨rfl, ha⟩; rw [hσ a ha]; exact hf a ha)

variable {k : Option BlockId} {B : BehaviourOf (StateM Level)} (h : HooksOK K m dt dc k B)

include h

theorem lift_neighborChanged {p : Pos} {b : BlockId} {mv : Bool} (hp : At K k p) :
    InvM K m dt dc T (liftM (B.neighborChanged p b mv) : M Unit) :=
  InvM.lift (h.neighborChanged p b mv hp)

theorem lift_onPlace {p : Pos} {o : Block} {mv : Bool} (hp : At K k p) :
    InvM K m dt dc T (liftM (B.onPlace p o mv) : M Unit) :=
  InvM.lift (h.onPlace p o mv hp)

theorem lift_affectNeighborsAfterRemoval {p : Pos} {mv : Bool} (hp : At K k p) :
    InvM K m dt dc T (liftM (B.affectNeighborsAfterRemoval p mv) : M Unit) :=
  InvM.lift (h.affectNeighborsAfterRemoval p mv hp)

theorem lift_updateShape {p q : Pos} {d : Direction} {s : Block} (hs : Good K s)
    (hp : At K k p) :
    InvM K m dt dc (fun b => Is K p b) (liftM (B.updateShape p d q s) : M Block) :=
  InvM.lift (h.updateShape p d q s hs hp)

theorem lift_updateIndirectNeighbourShapes {p : Pos} {f n : ℕ} (hp : At K k p) :
    InvM K m dt dc T (liftM (B.updateIndirectNeighbourShapes p f n) : M Unit) :=
  InvM.lift (h.updateIndirectNeighbourShapes p f n hp)

theorem lift_tick {p : Pos} (hp : At K k p) : InvM K m dt dc T (liftM (B.tick p) : M Unit) :=
  InvM.lift (h.tick p hp)

theorem lift_triggerEvent {p : Pos} {a b : ℤ} (hp : At K k p) :
    InvM K m dt dc T (liftM (B.triggerEvent p a b) : M Bool) :=
  InvM.lift (h.triggerEvent p a b hp)

theorem lift_preRemoveSideEffects {p : Pos} (hk : k = none) (hp : At K k p) :
    InvM K m dt dc T (liftM (B.preRemoveSideEffects p) : M Unit) :=
  InvM.lift (h.preRemoveSideEffects hk p hp)

theorem lift_blockEntityTick {p : Pos} (hp : At K k p) :
    InvM K m dt dc T (liftM (B.blockEntityTick p) : M Unit) :=
  InvM.lift (h.blockEntityTick p hp)

theorem lift_useWithoutItem {p : Pos} {d : Direction} (hk : k = none) (hp : At K k p) :
    InvM K m dt dc T (liftM (B.useWithoutItem p d) : M Bool) :=
  InvM.lift (h.useWithoutItem hk p d hp)

end Lift

/-- Closes the postcondition of a `pure`: it holds trivially, by computation, by hypothesis, or
it says that a list of allowed blocks with one more allowed block is one. -/
macro "inv_pure" : tactic =>
  `(tactic| first
    | exact trivial | exact rfl | assumption | exact allOK_snoc (by assumption) (by assumption))

/-- Finds that a position is of the kind of a block: from the context, or from the fact that
the block fits the position. -/
macro "at_tac" : tactic =>
  `(tactic| first | infer_instance | exact Is.at (h := by assumption))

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
      | (with_reducible apply InvM.forIn (Q := AllOK _) allOK_nil; intro _ _ _ _)
      | (with_reducible apply InvM.forIn (Q := T) trivial; intro _ _ _ _)
      | (with_reducible apply InvM.get_bind'; intro _ _ _; refine ⟨rfl, ?_⟩)
      | (with_reducible apply InvM.bind; rotate_left; intro _ _; rotate_right)
      | (with_reducible apply InvM.ite <;> intro _)
      | with_reducible exact lift_neighborChanged (by assumption) (by at_tac)
      | with_reducible exact lift_onPlace (by assumption) (by at_tac)
      | with_reducible exact lift_affectNeighborsAfterRemoval (by assumption) (by at_tac)
      | with_reducible exact lift_updateShape (by assumption) (by assumption) (by at_tac)
      | with_reducible exact lift_updateIndirectNeighbourShapes (by assumption) (by at_tac)
      | with_reducible exact lift_tick (by assumption) (by at_tac)
      | with_reducible exact lift_triggerEvent (by assumption) (by at_tac)
      | with_reducible exact lift_preRemoveSideEffects (by assumption) (by assumption) (by at_tac)
      | with_reducible exact lift_blockEntityTick (by assumption) (by at_tac)
      | with_reducible exact lift_useWithoutItem (by assumption) (by assumption) (by at_tac)
      $[| $alts']*
      | dsimp only
      | split)

/-- Makes the definitions of `formal/Redstone/Redstone/Mechanics` that have a lemma in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance/Basic.lean` irreducible in the rest of the file,
so that `inv`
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

theorem getBlock_inv (p : Pos) : InvM K m dt dc (fun b => Is K p b) (getBlock p) :=
  fun _ _ _ g hl hg => ⟨⟨rfl, hl.blocks p⟩, ⟨g, hg, rfl⟩, hl⟩

theorem isRedstoneConductorAt_inv (p : Pos) : InvM K m dt dc T (isRedstoneConductorAt p) :=
  fun _ _ l g hl hg =>
    ⟨⟨(congrFun (Level.isRedstoneConductor_shiftR l dt dc g) p).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

attribute [local irreducible] Level.getBlock Level.isRedstoneConductorAt

/-- The behaviour of a block of the class, for the positions of its kind. -/
theorem behaviour_inv' {b : Block} (hb : Good K b) :
    InvM K m dt dc (HooksOK K m dt dc (kindOf b)) (behaviour b) :=
  fun _ henv _ g hl hg => ⟨⟨rfl, henv.1 b hb⟩, ⟨g, hg, rfl⟩, hl⟩

/-- The behaviour of a block that fits a position. -/
theorem behaviour_is {p : Pos} {b : Block} (hb : Is K p b) :
    InvM K m dt dc (HooksOK K m dt dc (kindOf b)) (behaviour b) :=
  behaviour_inv' hb.good

/-- The behaviour of an allowed block, for the positions without a container. -/
theorem behaviour_inv {b : Block} (hb : allowed K b = true) :
    InvM K m dt dc (HooksOK K m dt dc none) (behaviour b) := by
  have h := behaviour_inv' (K := K) (m := m) (dt := dt) (dc := dc) (Good.of_allowed hb)
  rw [kindOf_of_allowed hb] at h
  exact h

attribute [local irreducible] Level.behaviour

theorem setOverflow_inv : InvM K m dt dc T setOverflow :=
  InvM.modify fun _ _ hl => ⟨rfl, hl⟩

attribute [local irreducible] Level.setOverflow

/-! ### Block entities -/

/-- The block entity at `p` as it is: on the shifted level, the same with its time stamp
moved. -/
theorem peekBlockEntity_rel (p : Pos) :
    RelM K m dt dc (fun o o' => o' = o.map (BlockEntity.shiftStamp dt) ∧ BEat K p o)
      (peekBlockEntity p) (peekBlockEntity p) := by
  intro _ _ l g hl hg
  exact ⟨⟨Level.blockEntities_shiftR_apply l dt dc g p, hl.bes p⟩, ⟨g, hg, rfl⟩, hl⟩

/-- Reading a block entity that is there leaves the level as it is. -/
theorem getBlockEntity_some (q : Pos) (env : Env) (l : Level) (be : BlockEntity)
    (hbe : l.blockEntities q = some be) : run ((getBlockEntity q).run env) l = (some be, l) := by
  simp only [run, Level.getBlockEntity, Level.peekBlockEntity, bind, ReaderT.bind, StateT.bind,
    get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, pure,
    ReaderT.pure, StateT.pure, ReaderT.run, hbe]

/-- At a position without a container the block entity has no time stamp, and is the same on
both sides. -/
theorem peekBlockEntity_inv (p : Pos) [hp : At K none p] :
    InvM K m dt dc (OptBE K) (peekBlockEntity p) := by
  intro _ _ l g hl hg
  have hb : (l.blockEntities p).all (beOK K) = true := (hl.bes p).all
  have e0 : (l.shiftR dt dc g).blockEntities p = l.blockEntities p := by
    rw [Level.blockEntities_shiftR_apply]
    cases e : l.blockEntities p with
    | none => rfl
    | some be =>
      rw [e] at hb
      exact congrArg some (shiftStamp_of_beOK hb dt)
  exact ⟨⟨e0.symm, hb⟩, ⟨g, hg, rfl⟩, hl⟩

attribute [local irreducible] Level.peekBlockEntity

theorem map_insert {α β : Type} (f : α → β) (mp : PosMap α) (p : Pos) (v : α) :
    (mp.insert p v).map f = (mp.map f).insert p (f v) := by
  refine PosMap.ext fun q => ?_
  rw [PosMap.map_apply, PosMap.insert_apply, PosMap.insert_apply, PosMap.map_apply]
  split <;> rfl

theorem map_erase {α β : Type} (f : α → β) (mp : PosMap α) (p : Pos) :
    (mp.erase p).map f = (mp.map f).erase p := by
  refine PosMap.ext fun q => ?_
  rw [PosMap.map_apply, PosMap.erase_apply, PosMap.erase_apply, PosMap.map_apply]
  split <;> rfl

/-- A level of the class with another block entity at `p` that is what `p` asks for. -/
theorem Joint.insertBE {l : Level} (hl : Joint K l) (p : Pos) {be : BlockEntity}
    (hbe : BEat K p (some be)) :
    Joint K { l with blockEntities := l.blockEntities.insert p be } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
  refine ⟨h1, h2, fun q => ?_, h4, h5, h6, h7, h8⟩
  change BEat K q ((l.blockEntities.insert p be) q)
  rw [PosMap.insert_apply]
  split
  · next hq =>
    rw [hq]
    exact hbe
  · exact h3 q

theorem BEat.of_beOK {p : Pos} {be : BlockEntity} (hbe : beOK K be = true) [hp : At K none p] :
    BEat K p (some be) :=
  ⟨fun _ => hbe, fun k hk => absurd (hp.out.trans hk) (by simp)⟩

theorem BEat.none {p : Pos} [hp : At K none p] : BEat K p none :=
  ⟨fun _ => rfl, fun k hk => absurd (hp.out.trans hk) (by simp)⟩

/-- Writing a block entity: on the shifted level the block entity with its time stamp moved
is written. -/
theorem setBlockEntity_rel (p : Pos) {be : BlockEntity} (hbe : BEat K p (some be)) :
    RelM K m dt dc (fun _ _ => True) (setBlockEntity p be)
      (setBlockEntity p (BlockEntity.shiftStamp dt be)) := by
  intro _ _ l g hl hg
  refine ⟨trivial, ⟨g, hg, ?_⟩, hl.insertBE p hbe⟩
  have e : (l.blockEntities.insert p be).map (BlockEntity.shiftStamp dt) =
      (l.blockEntities.map (BlockEntity.shiftStamp dt)).insert p
        (BlockEntity.shiftStamp dt be) := map_insert _ _ _ _
  exact (congrArg (fun mp => ({ l.shiftR dt dc g with blockEntities := mp } : Level)) e.symm)

theorem setBlockEntity_inv (p : Pos) {be : BlockEntity} (hbe : beOK K be = true)
    [hp : At K none p] : InvM K m dt dc T (setBlockEntity p be) := by
  have h := setBlockEntity_rel (K := K) (m := m) (dt := dt) (dc := dc) p (BEat.of_beOK hbe)
  rw [shiftStamp_of_beOK hbe] at h
  exact fun env henv l g hl hg => ⟨⟨rfl, trivial⟩, (h env henv l g hl hg).2⟩

theorem removeBlockEntityTicker_inv (p : Pos) : InvM K m dt dc T (removeBlockEntityTicker p) :=
  InvM.modify fun _ _ hl => ⟨rfl, hl⟩

theorem addBlockEntityTicker_inv (p : Pos) : InvM K m dt dc T (addBlockEntityTicker p) := by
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

theorem removeBlockEntity_inv (p : Pos) [hp : At K none p] :
    InvM K m dt dc T (removeBlockEntity p) := by
  have h : InvM K m dt dc T (modify (fun l : Level =>
      { l with blockEntities := l.blockEntities.erase p }) : M Unit) := by
    refine InvM.modify fun l g hl => ⟨?_, ?_⟩
    · exact congrArg (fun mp => ({ l.shiftR dt dc g with blockEntities := mp } : Level))
        (map_erase _ _ _).symm
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
      refine ⟨h1, h2, fun q => ?_, h4, h5, h6, h7, h8⟩
      change BEat K q ((l.blockEntities.erase p) q)
      rw [PosMap.erase_apply]
      split
      · next hq =>
        rw [hq]
        exact BEat.none
      · exact h3 q
  unfold removeBlockEntity
  inv [h, removeBlockEntityTicker_inv p]

theorem getBlockEntity_inv (p : Pos) [hp : At K none p] :
    InvM K m dt dc (OptBE K) (getBlockEntity p) := by
  unfold getBlockEntity
  dsimp only
  refine InvM.bind (peekBlockEntity_inv p) fun o ho => ?_
  split
  · exact InvM.pure ho
  · refine InvM.bind (getBlock_inv p) fun state hstate =>
      InvM.ite (fun _ => InvM.pure rfl) fun _ => ?_
    have hk : kindOf state = none := hstate.kind.trans hp.out.symm
    refine InvM.bind (behaviour_is hstate) fun b hb => ?_
    split
    · rename_i be heq
      have hbe : beOK K be = true := beOK_of_all (hb.newBlockEntity hk) heq
      refine InvM.bind (Q := T) (setBlockEntity_inv p hbe) fun _ _ => ?_
      exact InvM.ite
        (fun _ => InvM.bind (Q := T) (addBlockEntityTicker_inv p) fun _ _ => InvM.pure hbe)
        fun _ => InvM.pure hbe
    · exact InvM.pure rfl

/-- **Reading a block entity**, wherever it is: on the shifted level it is the same block
entity with its time stamp moved, and it is what the position asks for. -/
theorem getBlockEntity_rel (p : Pos) :
    RelM K m dt dc (fun o o' => o' = o.map (BlockEntity.shiftStamp dt) ∧ BEat K p o)
      (getBlockEntity p) (getBlockEntity p) := by
  cases hk : K.kind p with
  | none =>
    haveI : At K none p := ⟨hk.symm⟩
    intro env henv l g hl hg
    obtain ⟨⟨h1, h2⟩, h3⟩ :=
      getBlockEntity_inv (K := K) (m := m) (dt := dt) (dc := dc) p env henv l g hl hg
    refine ⟨⟨?_, fun _ => h2, fun k' hk' => absurd (hk.symm.trans hk') (by simp)⟩, h3⟩
    rw [← h1]
    generalize (run ((getBlockEntity p).run env) l).1 = o at h2
    cases o with
    | none => rfl
    | some be => exact congrArg some (shiftStamp_of_beOK h2 dt).symm
  | some k =>
    intro env henv l g hl hg
    obtain ⟨be, hbe, hbk⟩ := (hl.bes p).2 k hk
    have hbe' : (l.shiftR dt dc g).blockEntities p = some (BlockEntity.shiftStamp dt be) :=
      (Level.blockEntities_shiftR_apply l dt dc g p).trans
        (congrArg (Option.map (BlockEntity.shiftStamp dt)) hbe)
    rw [getBlockEntity_some p env l be hbe, getBlockEntity_some p env _ _ hbe']
    refine ⟨⟨rfl, ?_⟩, ⟨g, hg, rfl⟩, hl⟩
    have := hl.bes p
    rw [hbe] at this
    exact this

attribute [local irreducible] Level.getBlockEntity Level.removeBlockEntity

/-! ### Scheduled ticks, block events, drops -/

theorem scheduleTick_inv (p : Pos) (block : BlockId) (delay : ℕ) (priority : TickPriority) :
    InvM K m dt dc T (scheduleTick p block delay priority) := by
  refine InvM.modify (fun l g hl => ⟨?_, ?_⟩) (fun l => ?_)
  · have hs : hasScheduledTick { l.shiftR dt dc g with
        subTickCount := (l.shiftR dt dc g).subTickCount + 1 } p block =
        hasScheduledTick { l with subTickCount := l.subTickCount + 1 } p block :=
      hasScheduledTick_shift l dt dc p block
    simp only [hs]
    cases l
    split
    · simp only [Level.shiftR, Level.withRandom, Level.shiftStamped, Level.shift, Level.mk.injEq, true_and, and_true]
      omega
    · simp [Level.shiftR, Level.withRandom, Level.shiftStamped, Level.shift, ScheduledTickOf.shift]
      omega
  · dsimp only
    split <;> exact hl
  · dsimp only
    split <;> rfl

attribute [local irreducible] Level.scheduleTick

theorem blockEvent_inv (p : Pos) (block : BlockId) (a b : ℤ) :
    InvM K m dt dc T (blockEvent p block a b) := by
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
    InvM K m dt dc T (gameEvent event p context) :=
  fun _ henv => henv.2 event p context

attribute [local irreducible] Level.gameEvent

/-- A reaction that begins by asking the game rule `block_drops`: in a calm level the rule is
off, so what is left to prove is the branch for that. -/
macro "drops_off" : tactic => `(tactic|
  (refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
   have hb : l.blockDrops = false := hl.noDrops
   simp only [hb, Bool.false_eq_true, ↓reduceIte]))

theorem getDrops_inv (state : Block) (p : Pos) (be : Option BlockEntity) :
    InvM K m dt dc T (getDrops state p be) := by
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

theorem spawnAfterBreak_inv {state : Block} (hs : allowed K state = true) (p : Pos)
    (dropExperience : Bool) : InvM K m dt dc T (spawnAfterBreak state p dropExperience) := by
  unfold spawnAfterBreak
  rw [afterBreak_of_allowed hs]
  exact InvM.pure trivial

attribute [local irreducible] Level.spawnAfterBreak

theorem dropResources_inv {state : Block} (hs : allowed K state = true) (p : Pos)
    (be : Option BlockEntity) : InvM K m dt dc T (dropResources state p be) := by
  unfold dropResources
  refine InvM.bind (getDrops_inv state p be) fun drops _ => ?_
  drops_off
  have hm := InvM.modify_random (K := K) (m := m) (dt := dt) (dc := dc)
    (iterate (·.nextDouble53.2) (3 * drops.length))
  inv [spawnAfterBreak_inv hs p true, hm]

attribute [local irreducible] Level.dropResources

/-! ### The neighbour updater -/

theorem enqueueUpdate_inv {u : NeighborUpdate} (hu : UpdOK K u) :
    InvM K m dt dc T (enqueueUpdate u) := by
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

theorem addAndRun_inv {kick : M Unit} (hk : InvM K m dt dc T kick) {u : NeighborUpdate}
    (hu : UpdOK K u) : InvM K m dt dc T (Core.addAndRun kick u) := by
  unfold Core.addAndRun
  inv [enqueueUpdate_inv hu]

attribute [local irreducible] Level.Core.addAndRun

theorem core_updateNeighborsAtExceptFromFacing_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (p : Pos) (block : BlockId)
    (skip : Option Direction) :
    InvM K m dt dc T (Core.updateNeighborsAtExceptFromFacing kick p block skip) :=
  addAndRun_inv hk trivial

theorem core_updateNeighborsAt_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (p : Pos) (block : BlockId) :
    InvM K m dt dc T (Core.updateNeighborsAt kick p block) :=
  addAndRun_inv hk trivial

theorem core_neighborChanged_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (p : Pos) (block : BlockId) :
    InvM K m dt dc T (Core.neighborChanged kick p block) :=
  addAndRun_inv hk trivial

theorem core_neighborChangedFor_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    {state : Block} (p : Pos) (hs : Is K p state)
    (block : BlockId) (moved : Bool) :
    InvM K m dt dc T (Core.neighborChangedFor kick state p block moved) :=
  addAndRun_inv hk hs

theorem core_neighborShapeChanged_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (dir : Direction) (p q : Pos) {neighborState : Block}
    (hs : Good K neighborState) (flags limit : ℕ) :
    InvM K m dt dc T (Core.neighborShapeChanged kick dir p q neighborState flags limit) :=
  addAndRun_inv hk hs

attribute [local irreducible] Level.Core.updateNeighborsAtExceptFromFacing
  Level.Core.updateNeighborsAt Level.Core.neighborChanged Level.Core.neighborChangedFor
  Level.Core.neighborShapeChanged

theorem core_updateNeighbourShapes_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    {state : Block} (hs : Good K state) (p : Pos)
    (flags limit : ℕ) : InvM K m dt dc T (Core.updateNeighbourShapes kick state p flags limit) :=
  InvM.forM fun _ _ => core_neighborShapeChanged_inv hk _ _ _ hs _ _

attribute [local irreducible] Level.Core.updateNeighbourShapes

theorem core_updateNeighbourForOutputSignal_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (p : Pos) (block : BlockId) :
    InvM K m dt dc T (Core.updateNeighbourForOutputSignal kick p block) := by
  unfold Core.updateNeighbourForOutputSignal
  refine InvM.forM fun d _ => ?_
  inv [getBlock_inv _, isRedstoneConductorAt_inv _,
    core_neighborChangedFor_inv hk _ (by assumption) _ _]

attribute [local irreducible] Level.Core.updateNeighbourForOutputSignal

theorem setBlockRaw_inv (p : Pos) {state : Block} (hs : Is K p state) :
    InvM K m dt dc T (modify (·.setBlockRaw p state) : M Unit) := by
  refine InvM.modify fun l g hl => ⟨rfl, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
  refine ⟨fun q => ?_, h2, h3, h4, h5, h6, h7, h8⟩
  change Is K q ((l.world.set p state).blockAt q)
  rw [World.blockAt_set]
  split
  · next hq =>
    rw [hq]
    exact hs
  · exact h1 q

/-- A container is no rail. -/
theorem isRail_of_kindOf {b : Block} {k : BlockId} (h : kindOf b = some k) :
    b.isRail = false := by
  cases b <;> first
    | rfl
    | (cases h <;> done)

/-- A container has a block entity. -/
theorem hasBlockEntity_of_kindOf {b : Block} {k : BlockId} (h : kindOf b = some k) :
    b.hasBlockEntity = true := by
  cases b with
  | hopper s => rcases s with ⟨_ | _, _ | _ | _ | _ | _⟩ <;> rfl
  | chest s => rcases s with ⟨_ | _ | _ | _, _ | _ | _, _ | _⟩ <;> rfl
  | barrel s => rfl
  | dropper s => rfl
  | dispenser s => rfl
  | _ => cases h

/-- Air is no container. -/
theorem kindOf_of_isAir {b : Block} (h : b.isAir = true) : kindOf b = none := by
  cases b with
  | hopper s => rcases s with ⟨_ | _, _ | _ | _ | _ | _⟩ <;> cases h
  | chest s => rcases s with ⟨_ | _ | _ | _, _ | _ | _, _ | _⟩ <;> cases h
  | barrel s => cases h
  | dropper s => cases h
  | dispenser s => cases h
  | _ => rfl

/-- The block entity of a container of the kind of a block is one the block keeps. -/
theorem valid_of_kind {state : Block} {be : BlockEntity} {k : BlockId}
    (hk : kindOf state = some k) (hb : beKind be = some k) :
    (BlockEntity.new? state.id).any (·.ctorIdx == be.ctorIdx) = true := by
  cases state <;> first
    | (cases hk <;> done)
    | (cases be <;> first
        | rfl
        | (cases hb <;> done)
        | (cases hk; cases hb <;> done))

/-- The result of `setBlockInChunk`, if there is one, is a block that fits the position. -/
@[reducible] def OptOK (K : Kinds) (p : Pos) (o : Option Block) : Prop :=
  match o with
  | some b => Is K p b
  | none => True

/-- The update with which `runNext` continues, if there is one, only carries allowed blocks. -/
@[reducible] def OptUpdOK (K : Kinds) (o : Option NeighborUpdate) : Prop :=
  match o with
  | some u => UpdOK K u
  | none => True

theorem core_setBlockInChunk_inv (p : Pos) {state : Block} (hs : Is K p state)
    (flags : ℕ) : InvM K m dt dc (OptOK K p) (Core.setBlockInChunk p state flags) := by
  unfold Core.setBlockInChunk
  dsimp only
  refine InvM.bind (getBlock_inv p) fun old hold => ?_
  have hm := setBlockRaw_inv (K := K) (m := m) (dt := dt) (dc := dc) p hs
  cases hk : kindOf state with
  | none =>
    -- no container: the block entity of the old block goes, that of the new one is created
    haveI : At K none p := hs.at_none hk
    have hko : kindOf old = none := hold.kind.trans (hs.kind.symm.trans hk)
    repeat' first
      | with_reducible assumption
      | (with_reducible apply InvM.pure; first | exact trivial | assumption)
      | with_reducible exact getBlock_inv _
      | with_reducible exact behaviour_is hold
      | with_reducible exact behaviour_is hs
      | with_reducible exact peekBlockEntity_inv _
      | with_reducible exact removeBlockEntity_inv _
      | with_reducible exact addBlockEntityTicker_inv _
      | with_reducible exact removeBlockEntityTicker_inv _
      | exact setBlockEntity_inv _ (beOK_of_all (HooksOK.newBlockEntity (by assumption) hk)
          (by assumption))
      | with_reducible exact lift_onPlace (by assumption) (by at_tac)
      | with_reducible exact lift_affectNeighborsAfterRemoval (by assumption) (by at_tac)
      | with_reducible exact lift_preRemoveSideEffects (by assumption) hko (by at_tac)
      | (with_reducible apply InvM.bind; on_goal 2 => intro _ _)
      | (with_reducible apply InvM.ite <;> intro _)
      | split
  | some k =>
    -- a container in another state: the block entity stays
    have hid : (old.id != state.id) = false := by
      rw [id_eq_of_kindOf (hold.kind.trans (hs.kind.symm.trans hk)) hk]
      exact bne_self_eq_false' _
    have hrail : state.isRail = false := isRail_of_kindOf hk
    have hbe : state.hasBlockEntity = true := hasBlockEntity_of_kindOf hk
    simp only [hid, hrail, hbe, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and]
    have hpeek : ∀ {A B : M (Option Block)}, InvM K m dt dc (OptOK K p) A →
        InvM K m dt dc (OptOK K p)
          (peekBlockEntity p >>= fun o =>
            if (o.any fun be =>
              (BlockEntity.new? state.id).any (·.ctorIdx == be.ctorIdx)) = true then A
            else B) := by
      intro A B hA
      refine InvM.bind_rel (peekBlockEntity_rel p) (fun o _ => ?_) fun o ho => ?_
      · rcases o with _ | be
        · rfl
        · cases be <;> rfl
      · obtain ⟨be, rfl, hbk⟩ := ho.2 k (hs.kind.symm.trans hk)
        have hv : (Option.any (fun be => (BlockEntity.new? state.id).any
            (·.ctorIdx == be.ctorIdx)) (some be)) = true := valid_of_kind hk hbk
        rw [ite_pos hv]
        exact hA
    repeat' first
      | with_reducible assumption
      | (with_reducible apply InvM.pure; first | exact trivial | assumption)
      | with_reducible exact getBlock_inv _
      | with_reducible exact behaviour_is hold
      | with_reducible exact behaviour_is hs
      | with_reducible exact addBlockEntityTicker_inv _
      | with_reducible exact removeBlockEntityTicker_inv _
      | with_reducible exact lift_onPlace (by assumption) (by at_tac)
      | (with_reducible apply hpeek)
      | (with_reducible apply InvM.bind; on_goal 2 => intro _ _)
      | (with_reducible apply InvM.ite <;> intro _)
      | split

attribute [local irreducible] Level.Core.setBlockInChunk

theorem core_setBlock_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (p : Pos) {state : Block} (hs : Is K p state)
    (flags limit : ℕ) : InvM K m dt dc T (Core.setBlock kick p state flags limit) := by
  unfold Core.setBlock
  rw [Strict.pos_eq, Block.strict_eq]
  inv [core_setBlockInChunk_inv p hs flags, getBlock_inv _, core_updateNeighborsAt_inv hk _ _,
    core_updateNeighbourForOutputSignal_inv hk _ _, behaviour_is (by assumption),
    behaviour_is hs, core_updateNeighbourShapes_inv hk hs.good _ _ _]

attribute [local irreducible] Level.Core.setBlock

theorem core_destroyBlock_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (p : Pos) (drop : Bool) (limit : ℕ) [hp : At K none p] :
    InvM K m dt dc T (Core.destroyBlock kick p drop limit) := by
  unfold Core.destroyBlock
  refine InvM.bind (getBlock_inv p) fun state hstate => ?_
  have hs : allowed K state = true := hstate.allowed
  inv [dropResources_inv hs _ _, peekBlockEntity_inv p,
    core_setBlock_inv hk p (Is.of_allowed (allowed_fluidBlock hs)) _ _, gameEvent_inv _ _ _]

attribute [local irreducible] Level.Core.destroyBlock

theorem core_removeBlock_inv {kick : M Unit} (hk : InvM K m dt dc T kick) (p : Pos)
    (moved : Bool) [hp : At K none p] :
    InvM K m dt dc T (Core.removeBlock kick p moved) := by
  unfold Core.removeBlock
  refine InvM.bind (getBlock_inv p) fun state hstate => ?_
  have hs : allowed K state = true := hstate.allowed
  inv [core_setBlock_inv hk p (Is.of_allowed (allowed_fluidBlock hs)) _ _]

attribute [local irreducible] Level.Core.removeBlock

theorem core_updateOrDestroy_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (state : Block) {newState : Block} (p : Pos)
    (hs : Is K p newState) (flags limit : ℕ) :
    InvM K m dt dc T (Core.updateOrDestroy kick state newState p flags limit) := by
  unfold Core.updateOrDestroy
  refine InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.ite (fun hair => ?_) fun _ => InvM.discard (core_setBlock_inv hk p hs _ _)
  haveI : At K none p := hs.at_none (kindOf_of_isAir hair)
  exact InvM.discard (core_destroyBlock_inv hk p _ _)

attribute [local irreducible] Level.Core.updateOrDestroy

theorem core_executeShapeUpdate_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    (dir : Direction) (p q : Pos) {neighborState : Block}
    (hs : Good K neighborState) (flags limit : ℕ) :
    InvM K m dt dc T (Core.executeShapeUpdate kick dir p q neighborState flags limit) := by
  unfold Core.executeShapeUpdate
  simp only [Block.strict_eq]
  inv [getBlock_inv _, behaviour_is (by assumption),
    core_updateOrDestroy_inv hk _ _ (by assumption) _ _]

attribute [local irreducible] Level.Core.executeShapeUpdate

theorem core_runNext_inv {kick : M Unit} (hk : InvM K m dt dc T kick)
    {u : NeighborUpdate} (hu : UpdOK K u) :
    InvM K m dt dc (OptUpdOK K) (Core.runNext kick u) := by
  cases u with
  | shape dir ns p q flags limit =>
    have hs : Good K ns := hu
    simp only [Core.runNext]
    inv [core_executeShapeUpdate_inv hk dir p q hs flags limit]
  | simple p block =>
    simp only [Core.runNext]
    inv [getBlock_inv _, behaviour_is (by assumption)]
  | full state p block moved =>
    haveI hs : Is K p state := hu
    simp only [Core.runNext]
    inv [behaviour_is hs]
  | multi source block skip idx =>
    simp only [Core.runNext, Strict.pos_eq, Strict.nat_eq]
    inv [getBlock_inv _, behaviour_is (by assumption)]

attribute [local irreducible] Level.Core.runNext

theorem runUpdatesLoop_inv (fuel : ℕ) : InvM K m dt dc T (runUpdatesLoop fuel) := by
  induction fuel with
  | zero =>
    refine InvM.modify fun l g hl => ⟨rfl, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hl
    exact ⟨h1, h2, h3, h4, h5, h6, updOK_nil, updOK_nil⟩
  | succ fuel ih =>
    rw [runUpdatesLoop_succ]
    refine InvM.get_bind fun l g hl hg => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
    have hall : ∀ u ∈ l.updatesAdded ++ l.updateStack, UpdOK K u := fun u hu =>
      (List.mem_append.1 hu).elim (h8 u) (h7 u)
    have e1 : (l.shiftR dt dc g).updatesAdded = l.updatesAdded := rfl
    have e2 : (l.shiftR dt dc g).updateStack = l.updateStack := rfl
    rw [e1, e2]
    rcases hlist : l.updatesAdded ++ l.updateStack with _ | ⟨u, rest⟩
    · refine RelM.set (s := { l with updateStack := [], updatesAdded := [], updateCount := 0 })
        g rfl hg ?_
      exact ⟨h1, h2, h3, h4, h5, h6, updOK_nil, updOK_nil⟩
    · rw [hlist] at hall
      have hu : UpdOK K u := hall u (List.mem_cons_self ..)
      have hrest : ∀ v ∈ rest, UpdOK K v := fun v hv => hall v (List.mem_cons_of_mem _ hv)
      refine RelM.bind (RelM.set
        (s := { l with updateStack := u :: rest, updatesAdded := [] }) g rfl hg
        ⟨h1, h2, h3, h4, h5, h6, hall, updOK_nil⟩) fun _ _ _ => ?_
      change InvM K m dt dc T _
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

theorem runUpdates_inv : InvM K m dt dc T runUpdates := runUpdatesLoop_inv _

attribute [local irreducible] Level.runUpdatesLoop Level.runUpdates

theorem updateNeighborsAt_inv (p : Pos) (block : BlockId) :
    InvM K m dt dc T (updateNeighborsAt p block) :=
  core_updateNeighborsAt_inv runUpdates_inv p block

theorem updateNeighborsAtExceptFromFacing_inv (p : Pos) (block : BlockId)
    (skip : Option Direction) :
    InvM K m dt dc T (updateNeighborsAtExceptFromFacing p block skip) :=
  core_updateNeighborsAtExceptFromFacing_inv runUpdates_inv p block skip

theorem neighborChanged_inv (p : Pos) (block : BlockId) :
    InvM K m dt dc T (Level.neighborChanged p block) :=
  core_neighborChanged_inv runUpdates_inv p block

theorem neighborShapeChanged_inv (dir : Direction) (p q : Pos) {neighborState : Block}
    (hs : allowed K neighborState = true) (flags limit : ℕ) :
    InvM K m dt dc T
      (Core.neighborShapeChanged runUpdates dir p q neighborState flags limit) :=
  core_neighborShapeChanged_inv runUpdates_inv dir p q (Good.of_allowed hs) flags limit

theorem neighborShapeChanged_good (dir : Direction) (p q : Pos) {neighborState : Block}
    (hs : Good K neighborState) (flags limit : ℕ) :
    InvM K m dt dc T
      (Core.neighborShapeChanged runUpdates dir p q neighborState flags limit) :=
  core_neighborShapeChanged_inv runUpdates_inv dir p q hs flags limit

theorem updateNeighbourShapes_inv {state : Block} (hs : allowed K state = true) (p : Pos)
    (flags limit : ℕ) : InvM K m dt dc T (updateNeighbourShapes state p flags limit) :=
  core_updateNeighbourShapes_inv runUpdates_inv (Good.of_allowed hs) p flags limit

/-- Setting a block that fits the position. -/
theorem setBlock_is (p : Pos) {state : Block} (hs : Is K p state) (flags limit : ℕ) :
    InvM K m dt dc T (setBlock p state flags limit) :=
  core_setBlock_inv runUpdates_inv p hs flags limit

/-- Setting an allowed block at a position without a container. -/
theorem setBlock_inv (p : Pos) {state : Block} (hs : allowed K state = true) (flags limit : ℕ)
    [At K none p] : InvM K m dt dc T (setBlock p state flags limit) :=
  setBlock_is p (Is.of_allowed hs) flags limit

theorem destroyBlock_inv (p : Pos) (drop : Bool) (limit : ℕ) [At K none p] :
    InvM K m dt dc T (destroyBlock p drop limit) :=
  core_destroyBlock_inv runUpdates_inv p drop limit

theorem removeBlock_inv (p : Pos) (moved : Bool) [At K none p] :
    InvM K m dt dc T (removeBlock p moved) :=
  core_removeBlock_inv runUpdates_inv p moved

theorem updateOrDestroy_inv (state : Block) {newState : Block} (hs : allowed K newState = true)
    (p : Pos) (flags limit : ℕ) [At K none p] :
    InvM K m dt dc T (updateOrDestroy state newState p flags limit) :=
  core_updateOrDestroy_inv runUpdates_inv state p (Is.of_allowed hs) flags limit

attribute [local irreducible] Level.updateNeighborsAt Level.updateNeighborsAtExceptFromFacing
  Level.neighborChanged Level.setBlock Level.removeBlock Level.destroyBlock
  Level.updateNeighbourShapes Level.updateOrDestroy


/-! ### Signals -/

/-- The signals that the environment gives the allowed blocks do not depend on the clocks.
This is the part of `EnvOK` that reading a signal needs; redstone dust reads signals in an
environment of its own (`Component.Dust.muted`), which has this property too. -/
def SigOK (K : Kinds) (dt dc : ℕ) (env : Env) : Prop :=
  ∀ b, Good K b → ∀ p, At K (kindOf b) p →
    (∀ l g d, (env.block b).signal (l.shiftR dt dc g) p d = (env.block b).signal l p d) ∧
      ∀ l g d,
        (env.block b).directSignal (l.shiftR dt dc g) p d = (env.block b).directSignal l p d

theorem EnvOK.sigOK {env : Env} (h : EnvOK K m dt dc env) : SigOK K dt dc env :=
  fun b hb p hp =>
    ⟨fun l g d => (h.1 b hb).signal l g p d hp, fun l g d => (h.1 b hb).directSignal l g p d hp⟩

theorem signalAt_shiftR {env : Env} (henv : SigOK K dt dc env) {l : Level} (hl : Joint K l)
    (g : JavaRandom) (p : Pos) (d : Direction) :
    (l.shiftR dt dc g).signalAt env p d = l.signalAt env p d := by
  have key : ∀ q d, (env.block (l.blockAt q)).signal (l.shiftR dt dc g) q d =
      (env.block (l.blockAt q)).signal l q d :=
    fun q d => (henv _ (hl.blocks q).good q (@Is.at K q _ (hl.blocks q))).1 l g d
  have key' : ∀ q d, (env.block (l.blockAt q)).directSignal (l.shiftR dt dc g) q d =
      (env.block (l.blockAt q)).directSignal l q d :=
    fun q d => (henv _ (hl.blocks q).good q (@Is.at K q _ (hl.blocks q))).2 l g d
  simp only [Level.signalAt, Level.directSignalTo, Level.directSignalAt, Level.blockAt_shiftR,
    Level.isRedstoneConductor_shiftR, key, key']

theorem directSignalAt_shiftR {env : Env} (henv : SigOK K dt dc env) {l : Level} (hl : Joint K l)
    (g : JavaRandom) (p : Pos) (d : Direction) :
    (l.shiftR dt dc g).directSignalAt env p d = l.directSignalAt env p d :=
  (henv _ (hl.blocks p).good p (@Is.at K p _ (hl.blocks p))).2 l g d

theorem hasNeighborSignalAt_shiftR {env : Env} (henv : SigOK K dt dc env) {l : Level}
    (hl : Joint K l) (g : JavaRandom) (p : Pos) :
    (l.shiftR dt dc g).hasNeighborSignalAt env p = l.hasNeighborSignalAt env p := by
  simp only [Level.hasNeighborSignalAt, signalAt_shiftR henv hl]

theorem bestNeighborSignalAt_shiftR {env : Env} (henv : SigOK K dt dc env) {l : Level}
    (hl : Joint K l) (g : JavaRandom) (p : Pos) :
    (l.shiftR dt dc g).bestNeighborSignalAt env p = l.bestNeighborSignalAt env p := by
  simp only [Level.bestNeighborSignalAt, signalAt_shiftR henv hl]

theorem getSignal_inv (p : Pos) (d : Direction) : InvM K m dt dc T (getSignal p d) :=
  fun _ henv _ g hl hg =>
    ⟨⟨(signalAt_shiftR henv.sigOK hl g p d).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

theorem getDirectSignal_inv (p : Pos) (d : Direction) : InvM K m dt dc T (getDirectSignal p d) :=
  fun _ henv _ g hl hg =>
    ⟨⟨(directSignalAt_shiftR henv.sigOK hl g p d).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

theorem hasNeighborSignal_inv (p : Pos) : InvM K m dt dc T (hasNeighborSignal p) :=
  fun _ henv _ g hl hg =>
    ⟨⟨(hasNeighborSignalAt_shiftR henv.sigOK hl g p).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

-- On Lean/Mathlib 4.36.0 (not on 4.37.0-rc1) the proof runs out of heartbeats unless
-- `Level.bestNeighborSignalAt` is irreducible: matching the goal unfolds its fold over the six
-- directions instead of the reaction.
attribute [local irreducible] Level.bestNeighborSignalAt in
theorem getBestNeighborSignal_inv (p : Pos) : InvM K m dt dc T (getBestNeighborSignal p) :=
  fun _ henv _ g hl hg =>
    ⟨⟨(bestNeighborSignalAt_shiftR henv.sigOK hl g p).symm, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

attribute [local irreducible] Level.getSignal Level.getDirectSignal Level.hasNeighborSignal
  Level.getBestNeighborSignal

theorem hasSignal_inv (p : Pos) (d : Direction) : InvM K m dt dc T (hasSignal p d) := by
  unfold hasSignal
  inv [getSignal_inv _ _]

attribute [local irreducible] Level.hasSignal

/-! ### The behaviours of the allowed blocks -/

/-- The reactions of a behaviour that a game tick of a level of the class can reach commute
with the shift at the positions of the kind `k`, its signals do not depend on the clocks, and
the block entity it creates, if `k` is `none`, is allowed. This is `HooksOK` for a behaviour
that is not closed yet. -/
structure BehOKAt (K : Kinds) (m : Bool) (dt dc : ℕ) (k : Option BlockId) (b : Behaviour) :
    Prop where
  signal : ∀ l g p d, At K k p → b.signal (l.shiftR dt dc g) p d = b.signal l p d
  directSignal : ∀ l g p d, At K k p →
    b.directSignal (l.shiftR dt dc g) p d = b.directSignal l p d
  analogSignal : ∀ l g p d, At K k p →
    b.analogSignal (l.shiftR dt dc g) p d = b.analogSignal l p d
  newBlockEntity : k = none → b.newBlockEntity.all (beOK K) = true
  neighborChanged : ∀ p s mv, At K k p → InvM K m dt dc T (b.neighborChanged p s mv)
  onPlace : ∀ p o mv, At K k p → InvM K m dt dc T (b.onPlace p o mv)
  affectNeighborsAfterRemoval : ∀ p mv, At K k p →
    InvM K m dt dc T (b.affectNeighborsAfterRemoval p mv)
  updateShape : ∀ p d q s, Good K s → At K k p →
    InvM K m dt dc (fun b => Is K p b) (b.updateShape p d q s)
  updateIndirectNeighbourShapes : ∀ p f n, At K k p →
    InvM K m dt dc T (b.updateIndirectNeighbourShapes p f n)
  tick : ∀ p, At K k p → InvM K m dt dc T (b.tick p)
  triggerEvent : ∀ p x y, At K k p → InvM K m dt dc T (b.triggerEvent p x y)
  preRemoveSideEffects : k = none → ∀ p, At K k p →
    InvM K m dt dc T (b.preRemoveSideEffects p)
  blockEntityTick : ∀ p, At K k p → InvM K m dt dc T (b.blockEntityTick p)
  useWithoutItem : k = none → ∀ p d, At K k p → InvM K m dt dc T (b.useWithoutItem p d)

/-- `BehOKAt` for a block that is no container, at the positions without a container: the
reactions of a behaviour that a game tick of a level of the class can reach commute with the
shift, its signals do not depend on the clocks, and the block entity it creates is allowed.
The position of a reaction is known to hold no container (`At K none p`, an instance in the
proof of each reaction). -/
structure BehOK (K : Kinds) (m : Bool) (dt dc : ℕ) (b : Behaviour) : Prop where
  signal : ∀ l g p d, b.signal (l.shiftR dt dc g) p d = b.signal l p d
  directSignal : ∀ l g p d, b.directSignal (l.shiftR dt dc g) p d = b.directSignal l p d
  analogSignal : ∀ l g p d, b.analogSignal (l.shiftR dt dc g) p d = b.analogSignal l p d
  newBlockEntity : b.newBlockEntity.all (beOK K) = true
  neighborChanged : ∀ p s mv, At K none p → InvM K m dt dc T (b.neighborChanged p s mv)
  onPlace : ∀ p o mv, At K none p → InvM K m dt dc T (b.onPlace p o mv)
  affectNeighborsAfterRemoval : ∀ p mv, At K none p →
    InvM K m dt dc T (b.affectNeighborsAfterRemoval p mv)
  updateShape : ∀ p d q s, Good K s → At K none p →
    InvM K m dt dc (fun b => allowed K b = true) (b.updateShape p d q s)
  updateIndirectNeighbourShapes : ∀ p f n, At K none p →
    InvM K m dt dc T (b.updateIndirectNeighbourShapes p f n)
  tick : ∀ p, At K none p → InvM K m dt dc T (b.tick p)
  triggerEvent : ∀ p x y, At K none p → InvM K m dt dc T (b.triggerEvent p x y)
  preRemoveSideEffects : ∀ p, At K none p → InvM K m dt dc T (b.preRemoveSideEffects p)
  blockEntityTick : ∀ p, At K none p → InvM K m dt dc T (b.blockEntityTick p)
  useWithoutItem : ∀ p d, At K none p → InvM K m dt dc T (b.useWithoutItem p d)

theorem BehOK.toAt {b : Behaviour} (h : BehOK K m dt dc b) : BehOKAt K m dt dc none b where
  signal l g p d _ := h.signal l g p d
  directSignal l g p d _ := h.directSignal l g p d
  analogSignal l g p d _ := h.analogSignal l g p d
  newBlockEntity _ := h.newBlockEntity
  neighborChanged := h.neighborChanged
  onPlace := h.onPlace
  affectNeighborsAfterRemoval := h.affectNeighborsAfterRemoval
  updateShape p d q s hs hp :=
    InvM.mono (fun _ hb => @Is.of_allowed K p _ hb hp) (h.updateShape p d q s hs hp)
  updateIndirectNeighbourShapes := h.updateIndirectNeighbourShapes
  tick := h.tick
  triggerEvent := h.triggerEvent
  preRemoveSideEffects _ := h.preRemoveSideEffects
  blockEntityTick := h.blockEntityTick
  useWithoutItem _ := h.useWithoutItem

/-- The behaviour of `BlockBehaviour` itself, for an allowed block. The behaviours of the
components are this one with some reactions replaced, and so are their proofs. -/
theorem behOK_inert {self : Block} (h : allowed K self = true) :
    BehOK K m dt dc (Behaviour.inert self) where
  signal _ _ _ _ := rfl
  directSignal _ _ _ _ := rfl
  analogSignal _ _ _ _ := rfl
  newBlockEntity := newBlockEntity_of_allowed h
  neighborChanged _ _ _ _ := InvM.pure trivial
  onPlace _ _ _ _ := InvM.pure trivial
  affectNeighborsAfterRemoval _ _ _ := InvM.pure trivial
  updateShape _ _ _ _ _ _ := InvM.pure h
  updateIndirectNeighbourShapes _ _ _ _ := InvM.pure trivial
  tick _ _ := InvM.pure trivial
  triggerEvent _ _ _ _ := InvM.pure trivial
  preRemoveSideEffects _ _ := InvM.pure trivial
  blockEntityTick _ _ := InvM.pure trivial
  useWithoutItem _ _ _ := InvM.pure trivial

theorem hooksOK_close {k : Option BlockId} {b : Behaviour} (hb : BehOKAt K m dt dc k b)
    {env : Env} (henv : EnvOK K m dt dc env) : HooksOK K m dt dc k (b.close env) where
  signal := hb.signal
  directSignal := hb.directSignal
  analogSignal := hb.analogSignal
  newBlockEntity := hb.newBlockEntity
  neighborChanged p s mv hp := hb.neighborChanged p s mv hp env henv
  onPlace p o mv hp := hb.onPlace p o mv hp env henv
  affectNeighborsAfterRemoval p mv hp := hb.affectNeighborsAfterRemoval p mv hp env henv
  updateShape p d q s hs hp := hb.updateShape p d q s hs hp env henv
  updateIndirectNeighbourShapes p f n hp :=
    hb.updateIndirectNeighbourShapes p f n hp env henv
  tick p hp := hb.tick p hp env henv
  triggerEvent p x y hp := hb.triggerEvent p x y hp env henv
  preRemoveSideEffects hk p hp := hb.preRemoveSideEffects hk p hp env henv
  blockEntityTick p hp := hb.blockEntityTick p hp env henv
  useWithoutItem hk p d hp := hb.useWithoutItem hk p d hp env henv

/-- At the bound of the nesting depth every reaction only records that the bound was reached;
a shape update answers with the block that is there. -/
theorem hooksOK_exhausted {k : Option BlockId} {b : Behaviour} (hb : BehOKAt K m dt dc k b) :
    HooksOK K m dt dc k b.exhausted where
  signal := hb.signal
  directSignal := hb.directSignal
  analogSignal := hb.analogSignal
  newBlockEntity := hb.newBlockEntity
  neighborChanged _ _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  onPlace _ _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  affectNeighborsAfterRemoval _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  updateShape p _ _ _ _ _ := fun _ g hl hg => ⟨⟨rfl, hl.blocks p⟩, ⟨g, hg, rfl⟩, hl⟩
  updateIndirectNeighbourShapes _ _ _ _ :=
    fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  tick _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  triggerEvent _ _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  preRemoveSideEffects _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  blockEntityTick _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩
  useWithoutItem _ _ _ _ := fun _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

/-- No block entity of the class listens to vibrations. -/
theorem vibrationData_of_beAt {p : Pos} {be : BlockEntity} (h : BEat K p (some be)) :
    Component.Sculk.vibrationData? be = none := by
  cases hk : K.kind p with
  | none =>
    have hb : beOK K be = true := h.1 hk
    cases be <;> first | rfl | exact absurd hb Bool.false_ne_true
  | some k =>
    obtain ⟨be', hbe, hb⟩ := h.2 k hk
    cases hbe
    cases be <;> first | rfl | (cases hb <;> done)

theorem onGameEvent_inv (event : String) (p : Pos) (context : GameEventContext) :
    InvM K m dt dc T (Component.Sculk.onGameEvent event p context) := by
  unfold Component.Sculk.onGameEvent Component.Sculk.onGameEventAt
  refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
  dsimp only
  refine InvM.forM fun q _ => InvM.bind_rel (getBlockEntity_rel q) (fun o _ => ?_) fun o ho => ?_
  · rcases o with _ | be
    · rfl
    · cases be <;> rfl
  · split
    · rename_i be
      have hv : Component.Sculk.vibrationData? be = none := vibrationData_of_beAt ho
      simp only [hv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact InvM.pure trivial
    · exact InvM.pure trivial

/-! ### The game tick -/

theorem tickBlock_inv (t : ScheduledTick) : InvM K m dt dc T (tickBlock t) := by
  unfold tickBlock
  inv [getBlock_inv _, behaviour_is (by assumption)]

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

theorem runScheduledTicks_inv : InvM K m dt dc T runScheduledTicks := by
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
    · change InvM K m dt dc T _
      refine InvM.bind (Q := T) (InvM.forM fun t _ => ?_) fun _ _ =>
        InvM.modify fun _ _ hl => ⟨rfl, hl⟩
      refine InvM.bind (Q := T) (InvM.modify fun l g hl => ⟨?_, hl⟩) fun _ _ => tickBlock_inv t
      cases l
      simp [Level.shiftR, Level.withRandom, Level.shiftStamped, Level.shift]
    · intro t
      rw [tickBlock_shift]

theorem runBlockEventsLoop_inv (fuel : ℕ) : InvM K m dt dc T (runBlockEventsLoop fuel) := by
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
      change InvM K m dt dc T _
      inv [getBlock_inv _, behaviour_is (by assumption)]

theorem runBlockEvents_inv : InvM K m dt dc T runBlockEvents := runBlockEventsLoop_inv _

attribute [local irreducible] Level.runScheduledTicks Level.runBlockEventsLoop
  Level.runBlockEvents

/-- A reaction that leaves calm levels and their shifts as they are. -/
theorem InvM.of_noop {x : M Unit} (h : ∀ env l, Joint K l → (x.run env).run l = ((), l))
    (h' : ∀ env l g, Joint K l →
      (x.run env).run (l.shiftR dt dc g) = ((), l.shiftR dt dc g)) :
    InvM K m dt dc T x := by
  intro env _ l g hl hg
  have e : run (x.run env) l = ((), l) := h env l hl
  have e' : run (x.run env) (l.shiftR dt dc g) = ((), l.shiftR dt dc g) := h' env l g hl
  rw [e, e']
  exact ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩

theorem runFluidTicks_inv : InvM K m dt dc T runFluidTicks :=
  InvM.of_noop (fun env l hl => runFluidTicks_of_empty env l hl.noFluidTicks hl.noFluidTicksToRun)
    fun env l g hl => runFluidTicks_of_empty env _
      (show l.fluidTicks.map _ = [] by rw [hl.noFluidTicks]; rfl)
      (show l.fluidTicksToRun.map _ = [] by rw [hl.noFluidTicksToRun]; rfl)

theorem tickChunks_inv : InvM K m dt dc T tickChunks :=
  InvM.of_noop (fun env l hl => tickChunks_of_speed_zero env l hl.noRandomTicks)
    fun env _ _ hl => tickChunks_of_speed_zero env _ hl.noRandomTicks

theorem tickEntities_inv : InvM K m dt dc T tickEntities := by
  unfold tickEntities
  refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
  dsimp only
  rw [hl.noEntities]
  exact InvM.pure trivial

theorem tickBlockEntities_inv : InvM K m dt dc T tickBlockEntities := by
  unfold tickBlockEntities
  refine InvM.bind (Q := T) (InvM.modify fun l g hl => ⟨rfl, hl⟩) fun _ _ =>
    InvM.get_bind' (R := T) fun l g hl => ⟨rfl, ?_⟩
  dsimp only
  refine InvM.bind (Q := T) (InvM.forM fun p _ => ?_) fun _ _ =>
    InvM.modify fun _ _ hl => ⟨rfl, hl⟩
  refine InvM.get_bind' (R := T) fun l g hl => ⟨?_, ?_⟩
  · have e : ((l.shiftR dt dc g).blockEntities p).isSome = (l.blockEntities p).isSome := by
      rw [Level.blockEntities_shiftR_apply, Option.isSome_map]
    have e2 : (l.shiftR dt dc g).blockEntityTickers = l.blockEntityTickers := rfl
    rw [e, e2]
  refine InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.bind (Q := T) (InvM.modify fun _ _ hl => ⟨rfl, hl⟩) fun _ _ => ?_
  inv [getBlock_inv _, behaviour_is (by assumption)]

attribute [local irreducible] Level.runFluidTicks Level.tickChunks Level.tickEntities
  Level.tickBlockEntities

theorem tickStart_inv : InvM K m dt dc T (modify fun l : Level => { l with
    gameTime := l.gameTime + 1
    handlingTick := true
    dayTime := if l.advanceTime then l.dayTime + 1 else l.dayTime
    lightWorld := l.world } : M Unit) := by
  refine InvM.modify fun l g hl => ⟨?_, hl⟩
  cases l
  simp only [Level.shiftR, Level.withRandom, Level.shiftStamped, Level.shift, Level.mk.injEq, true_and, and_true]
  refine ⟨by omega, ?_⟩
  split <;> omega

theorem tickMiddle_inv : InvM K m dt dc T (modify fun l : Level =>
    { l with handlingTick := false, tickedBlockEntities := [] } : M Unit) :=
  InvM.modify fun _ _ hl => ⟨rfl, hl⟩

theorem tick_inv : InvM K m dt dc T Level.tick := by
  unfold Level.tick
  inv [tickStart_inv, tickMiddle_inv, runScheduledTicks_inv, runFluidTicks_inv, tickChunks_inv,
    runBlockEvents_inv, tickEntities_inv, tickBlockEntities_inv]

/-! ### Inputs -/

theorem useWithoutItem_inv (p : Pos) (face : Direction) [hp : At K none p] :
    InvM K m dt dc T (Level.useWithoutItem p face) := by
  unfold Level.useWithoutItem Level.otherMenuGuard
  refine InvM.bind (getBlock_inv p) fun block hblock => ?_
  have hk : kindOf block = none := hblock.kind.trans hp.out.symm
  inv [setOverflow_inv, behaviour_is hblock]

theorem At.of_isNone {p : Pos} (h : (K.kind p).isNone = true) : At K none p :=
  ⟨(Option.isNone_iff_eq_none.1 h).symm⟩

/-- The inputs for which the commutation is proved, at positions without a container: a
player uses a block with an empty hand, an allowed block is set, a block is destroyed. Using an
item, and adding or removing an entity, are not among them. -/
def inputOK (K : Kinds) : Input → Bool
  | .use p _ => (K.kind p).isNone
  | .set p b _ => allowed K b && (K.kind p).isNone
  | .destroy p _ => (K.kind p).isNone
  | _ => false

theorem apply_inv {i : Input} (h : inputOK K i = true) : InvM K m dt dc T i.apply := by
  cases i
  case use p face =>
    haveI := At.of_isNone (K := K) (p := p) h
    exact InvM.discard (useWithoutItem_inv p face)
  case set p b flags =>
    have h' : allowed K b = true ∧ (K.kind p).isNone = true := by
      simpa [inputOK] using h
    haveI := At.of_isNone h'.2
    exact InvM.discard (setBlock_inv p h'.1 flags _)
  case destroy p drop =>
    haveI := At.of_isNone (K := K) (p := p) h
    exact InvM.discard (destroyBlock_inv p drop _)
  all_goals exact absurd h Bool.false_ne_true

end Mechanics

end ShiftInvariant

end Redstone
