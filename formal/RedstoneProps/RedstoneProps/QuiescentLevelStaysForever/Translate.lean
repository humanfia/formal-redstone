import RedstoneProps.QuiescentLevelStaysForever.Axioms
import RedstoneProps.QuiescentLevelStaysForever.Build
import RedstoneProps.QuiescentLevelStaysForever

/-!
# Moving a level: translation, and what is known about a frame rule

A proved circuit is a theorem about one level: these blocks at these positions and nothing
else. Two things one wants from it are out of its reach as it stands: the same circuit
somewhere else, and the same circuit as a part of a larger one. This file has the definitions
both need, the one case that is proved, and a precise account of what is not.

## What is here

* `Level.translate l v`: the level `l` with everything moved by the vector `v`: the blocks,
  the block entities, the scheduled ticks, the block events, the pending neighbour updates,
  the list of torch toggles and every other field that holds a position.
  `Level.blockAt_translate` and `Level.blockEntities_translate` say that the moved level has
  at `p + v` what the level had at `p`. Entities are not moved (their positions are `Float`);
  the definition is meant for levels without entities, as everything in this directory. A
  block entity is moved as it is: the coordinates a sculk sensor keeps of the vibration it
  heard (`VibrationInfo`) are not moved, so a level with a sensor that has heard something is
  outside the definition too.
* **A level at rest can be put anywhere** (`Rules.step_translate_of_quiescent`,
  `Rules.steps_translate_of_quiescent`): for a quiescent level a game tick commutes with the
  translation, under any rules. This is the frame rule in the one case in which it needs
  nothing about the blocks, because a quiescent level asks no block anything.
* **A certificate for a machine that moves** (`Rules.Glide`): `period` game ticks take the
  level to itself, moved by `v` and shifted in time by the period, up to the state of the
  random number generator. It is to a flying machine what `Rules.CycleUpToRandom` is to a
  clock: one comparison of two checkpoints, `Level.eq_of_beqBlocks (by circuit_decide)`.
  `Glide.blockAt` reads off it that after one period every block is `v` further on.
* **From one period to all of them, conditionally** (`Rules.glide_for_ever`,
  `Rules.blockAt_glide_for_ever`): *if* a game tick does the same thing to a level of the
  first period and to that level moved and shifted `k` times, whatever the state of the random
  number generator and up to that state, then after `k` periods the machine is `k • v` further
  on, for every `k`. `formal/RedstoneProps/RedstoneProps/FlyingMachineGlides.lean` has the
  certificate for the two-way flying machine (`glides`); the hypothesis is open.

## What is not here, precisely

**Translation invariance of the game tick for levels that are not at rest.** The statement
is `rules.step (l.translate v) = (rules.step l).translate v` (up to the random generator where
a block draws from it). It is the hypothesis of `glide_for_ever`, and it is not proved for any
block. As a statement about every level and every `v` it is *false* for the model, because
the model follows the game where the game looks at absolute coordinates:

* a piston refuses to move a block beyond the build height
  (`PistonMotion.isPushable` compares `pos.y` with `minY` and `maxY`);
* the blocks a piston moves are updated in the order of a Java `HashMap` of their positions,
  which the model reproduces from the positions' hash codes (`PistonMotion.javaHash`): a
  structure of several blocks can be updated in another order one block further on;
* random ticks pick their positions in a fixed box (`Level.randomTickBox`, which `translate`
  moves) from a generator that is not moved;
* entities are found in the order of the game's entity sections, which are cut at absolute
  coordinates (levels with entities are outside this directory in any case).

So a true theorem has to restrict the level (no random ticks; which blocks), the vector (not
out of the build height) and, for pistons, either the structure or the conclusion (the same
blocks, not necessarily the same order of updates). For the blocks that read only their
neighbours through `Pos.step`, which commutes with the translation (`Pos.step_offset`), the
proof would be an induction over the definitions a game tick can reach, as
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean` does for the time shift on levels of air,
stone, blocks of redstone, repeaters and torches: every reaction is shown to commute with the
translation. That is about the size of that file again for each family of blocks, and it is not
done. For the flying machine in particular the hypothesis of `glide_for_ever` asks for the same
*level* after every stroke, the order of the scheduled ticks included, and whether the `HashMap`
order lets that hold at every distance is not known.

**The frame rule proper**: a level that is the union of a proved circuit and other blocks,
none of them next to a cell the circuit reads or writes, steps as the circuit does on the
circuit's cells. Beyond translation invariance this needs *locality*: for every reaction of
every block of the circuit, a bound on the cells it reads and writes. The model has no such
bound as a theorem, and the bounds are not small: redstone dust reads cells two away, a
piston the whole line of blocks in front of it, and a block that changes tells its
neighbours, which tell theirs. A compositional proof (a 4-bit adder from four proved full
adders) therefore has to evaluate the whole level, as every theorem under `formal/RedstoneProps`
does. What can be said today is the degenerate case above: blocks at rest with no ticking
block entity do not disturb each other, because none of them does anything.
-/

namespace Redstone

namespace Pos

/-- The position moved by the vector `v`. -/
def offset (p v : Pos) : Pos := ⟨p.x + v.x, p.y + v.y, p.z + v.z⟩

/-- The opposite vector. -/
def neg (v : Pos) : Pos := ⟨-v.x, -v.y, -v.z⟩

/-- The vector `v` taken `k` times. -/
def scale (v : Pos) (k : ℕ) : Pos := ⟨k * v.x, k * v.y, k * v.z⟩

@[simp]
theorem offset_neg_offset (p v : Pos) : (p.offset v.neg).offset v = p := by
  ext <;> simp [offset, neg]

@[simp]
theorem offset_offset_neg (p v : Pos) : (p.offset v).offset v.neg = p := by
  ext <;> simp [offset, neg]

theorem offset_injective (v : Pos) : Function.Injective (offset · v) :=
  Function.LeftInverse.injective (g := (offset · v.neg)) fun p => offset_offset_neg p v

@[simp]
theorem offset_scale_zero (p v : Pos) : p.offset (v.scale 0) = p := by
  ext <;> simp [offset, scale]

theorem offset_scale_succ (p v : Pos) (k : ℕ) :
    p.offset (v.scale (k + 1)) = (p.offset v).offset (v.scale k) := by
  ext <;> simp [offset, scale] <;> ring

/-- Moving a position and stepping to a neighbour commute: what a block reads through
`Pos.step` moves with the block. -/
theorem step_offset (p v : Pos) (d : Direction) : (p.step d).offset v = (p.offset v).step d := by
  cases d <;> ext <;> simp [step, offset] <;> ring

end Pos

namespace PosMap

variable {α : Type}

/-- The map with every entry moved by the vector `v`. -/
def translate (m : PosMap α) (v : Pos) : PosMap α :=
  m.toList.foldl (fun acc e => acc.insert (e.1.offset v) e.2) empty

theorem foldl_offset_of_not_mem (v : Pos) (es : List (Pos × α)) (acc : PosMap α) (p : Pos)
    (h : ∀ x, (p, x) ∉ es) :
    (es.foldl (fun acc e => acc.insert (e.1.offset v) e.2) acc) (p.offset v) =
      acc (p.offset v) := by
  induction es generalizing acc with
  | nil => rfl
  | cons e es ih =>
    have hne : p.offset v ≠ e.1.offset v := fun heq => by
      have hp : p = e.1 := Pos.offset_injective v heq
      exact h e.2 (by rw [hp]; exact List.mem_cons_self)
    rw [List.foldl_cons, ih _ fun x hx => h x (List.mem_cons_of_mem _ hx), insert_apply]
    simp only [hne, ↓reduceIte]

theorem foldl_offset_of_mem (v : Pos) (es : List (Pos × α)) (acc : PosMap α) (p : Pos) (x : α)
    (hf : ∀ y y', (p, y) ∈ es → (p, y') ∈ es → y = y') (h : (p, x) ∈ es) :
    (es.foldl (fun acc e => acc.insert (e.1.offset v) e.2) acc) (p.offset v) = some x := by
  induction es generalizing acc with
  | nil => simp at h
  | cons e es ih =>
    rw [List.foldl_cons]
    by_cases hm : (p, x) ∈ es
    · exact ih _ (fun y y' hy hy' =>
        hf y y' (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ hy')) hm
    · have he : e = (p, x) := by
        rcases List.mem_cons.1 h with h | h
        · exact h.symm
        · exact absurd h hm
      have hno : ∀ y, (p, y) ∉ es := fun y hy => hm (by
        have hy' : y = x := hf y x (List.mem_cons_of_mem _ hy) h
        rw [← hy']
        exact hy)
      rw [foldl_offset_of_not_mem v es _ p hno, he, insert_apply]
      simp

/-- The moved map has at `p + v` what the map had at `p`. -/
theorem translate_apply (m : PosMap α) (v p : Pos) : m.translate v (p.offset v) = m p := by
  unfold translate
  cases hp : m p with
  | none =>
    rw [foldl_offset_of_not_mem v _ _ p fun x hx => by
      rw [mem_toList_iff, hp] at hx
      cases hx]
    rfl
  | some x =>
    exact foldl_offset_of_mem v _ _ p x (fun y y' hy hy' => by
      rw [mem_toList_iff] at hy hy'
      exact Option.some.inj (hy.symm.trans hy')) ((mem_toList_iff _ _ _).2 hp)

end PosMap

namespace World

/-- The world with every block moved by the vector `v`. -/
def translate (w : World) (v : Pos) : World :=
  ⟨w.cells.translate v, fun q => by
    rw [← Pos.offset_neg_offset q v, PosMap.translate_apply]
    exact w.noAir _⟩

/-- The moved world has at `p + v` the block the world had at `p`. -/
theorem blockAt_translate (w : World) (v p : Pos) :
    (w.translate v).blockAt (p.offset v) = w.blockAt p := by
  change ((w.cells.translate v) (p.offset v)).getD _ = _
  rw [PosMap.translate_apply]
  rfl

end World

namespace NeighborUpdate

/-- The pending neighbour update with its positions moved by `v`. -/
def translate (v : Pos) : NeighborUpdate → NeighborUpdate
  | .shape dir state pos neighborPos flags limit =>
    .shape dir state (pos.offset v) (neighborPos.offset v) flags limit
  | .simple pos block => .simple (pos.offset v) block
  | .full state pos block moved => .full state (pos.offset v) block moved
  | .multi source block skip idx => .multi (source.offset v) block skip idx

end NeighborUpdate

namespace Level

/-- The level with everything moved by the vector `v`: blocks, block entities, the lists of
ticking block entities, scheduled block and fluid ticks, block events, pending neighbour
updates, the recent torch toggles, the open menu, the box of the random ticks and the bound
tickers. The clocks, the counters and the random number generator are as they were. Entities
are not moved, and neither are coordinates kept inside a block entity (the vibration a sculk
sensor heard): the definition is for levels without either. -/
def translate (l : Level) (v : Pos) : Level :=
  { l with
    world := l.world.translate v
    lightWorld := l.lightWorld.translate v
    blockEntities := l.blockEntities.translate v
    blockEntityTickers := l.blockEntityTickers.map (·.offset v)
    pendingBlockEntityTickers := l.pendingBlockEntityTickers.map (·.offset v)
    tickedBlockEntities := l.tickedBlockEntities.map (·.offset v)
    ticks := l.ticks.map fun t => { t with pos := t.pos.offset v }
    ticksToRun := l.ticksToRun.map fun t => { t with pos := t.pos.offset v }
    fluidTicks := l.fluidTicks.map fun t => { t with pos := t.pos.offset v }
    fluidTicksToRun := l.fluidTicksToRun.map fun t => { t with pos := t.pos.offset v }
    blockEvents := l.blockEvents.map fun e => { e with pos := e.pos.offset v }
    updateStack := l.updateStack.map (NeighborUpdate.translate v)
    updatesAdded := l.updatesAdded.map (NeighborUpdate.translate v)
    recentTorchToggles := l.recentTorchToggles.map fun e => (e.1.offset v, e.2)
    playerMenu := l.playerMenu.map (·.offset v)
    randomTickBox := l.randomTickBox.map fun b => (b.1.offset v, b.2.offset v)
    blockEntityTickerStates := l.blockEntityTickerStates.map fun e => (e.1.offset v, e.2) }

/-- The moved level has at `p + v` the block the level had at `p`. -/
@[simp]
theorem blockAt_translate (l : Level) (v p : Pos) :
    (l.translate v).blockAt (p.offset v) = l.blockAt p :=
  World.blockAt_translate l.world v p

/-- The moved level has at `p + v` the block entity the level had at `p`. -/
@[simp]
theorem blockEntities_translate (l : Level) (v p : Pos) :
    (l.translate v).blockEntities (p.offset v) = l.blockEntities p :=
  PosMap.translate_apply l.blockEntities v p

@[simp]
theorem overflow_translate (l : Level) (v : Pos) : (l.translate v).overflow = l.overflow := rfl

@[simp]
theorem gameTime_translate (l : Level) (v : Pos) : (l.translate v).gameTime = l.gameTime := rfl

theorem translate_withRandom (l : Level) (g : JavaRandom) (v : Pos) :
    (l.withRandom g).translate v = (l.translate v).withRandom g := rfl

theorem translate_advance (l : Level) (n : ℕ) (v : Pos) :
    (l.advance n).translate v = (l.translate v).advance n := rfl

/-- A level at rest is at rest wherever it is put. -/
theorem Quiescent.translate {l : Level} (h : l.Quiescent) (v : Pos) :
    (l.translate v).Quiescent := by
  simp only [Quiescent, quiescent, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    and_assoc] at h ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := h
  simp only [Level.translate, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄,
    List.map_nil, and_self]

/-- One period of a machine that moves: the level moved by `v` and shifted in time by
`period`, with `dc` more ticks scheduled. -/
def glide (l : Level) (v : Pos) (period dc : ℕ) : Level :=
  (l.translate v).shiftStamped period dc

@[simp]
theorem blockAt_glide (l : Level) (v : Pos) (period dc : ℕ) (p : Pos) :
    (l.glide v period dc).blockAt (p.offset v) = l.blockAt p :=
  blockAt_translate l v p

theorem glide_withRandom (l : Level) (g : JavaRandom) (v : Pos) (period dc : ℕ) :
    (l.withRandom g).glide v period dc = (l.glide v period dc).withRandom g := rfl

/-- After `k` periods of gliding every block is `k` times `v` further on. -/
theorem blockAt_iterate_glide (v : Pos) (period dc k : ℕ) (l : Level) (p : Pos) :
    ((fun a : Level => a.glide v period dc)^[k] l).blockAt (p.offset (v.scale k)) =
      l.blockAt p := by
  induction k generalizing l p with
  | zero => rw [Pos.offset_scale_zero]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Pos.offset_scale_succ, ih, blockAt_glide]

end Level

namespace Rules

variable (r : Rules)

/-- **A game tick of a level at rest commutes with moving the level**, whatever the rules: a
circuit at rest is at rest wherever it is put. -/
theorem step_translate_of_quiescent {l : Level} (h : l.Quiescent) (v : Pos) :
    r.step (l.translate v) = (r.step l).translate v := by
  rw [step_of_quiescent r (h.translate v), step_of_quiescent r h, Level.translate_advance]

/-- Any number of game ticks of a level at rest commute with moving the level. -/
theorem steps_translate_of_quiescent {l : Level} (h : l.Quiescent) (v : Pos) (n : ℕ) :
    r.steps n (l.translate v) = (r.steps n l).translate v := by
  rw [steps_of_quiescent r (h.translate v), steps_of_quiescent r h, Level.translate_advance]

/-- A **certificate for a machine that moves**: `period` game ticks take the level `l` to
itself, moved by the vector `v` and shifted in time by the period with `dc` more ticks
scheduled (`Level.glide`), except for the state of the random number generator. For
checkpoints this is one comparison: `⟨_, Level.eq_of_beqBlocks (by circuit_decide)⟩`.

It says that the machine makes one stroke. That it goes on for ever is `glide_for_ever`, under
a hypothesis that is not proved for any block. -/
def Glide (l : Level) (v : Pos) (period dc : ℕ) : Prop :=
  ∃ random, r.steps period l = (l.glide v period dc).withRandom random

variable {r}

/-- After one period every block of the machine is `v` further on. -/
theorem Glide.blockAt {l : Level} {v : Pos} {period dc : ℕ} (h : r.Glide l v period dc)
    (p : Pos) : (r.steps period l).blockAt (p.offset v) = l.blockAt p := by
  obtain ⟨random, h⟩ := h
  rw [h]
  exact Level.blockAt_glide l v period dc p

/-- After one period the model has reached a bound only if it had before. -/
theorem Glide.overflow {l : Level} {v : Pos} {period dc : ℕ} (h : r.Glide l v period dc) :
    (r.steps period l).overflow = l.overflow := by
  obtain ⟨random, h⟩ := h
  rw [h]
  rfl

variable (r)

/-- From one stroke to all of them, **if** a game tick does to a level of the first period,
moved and shifted `k` times and with any state of the random number generator, what it does to
the level itself, up to the state of the generator: then `i` game ticks after `k` periods the
level is the level `i` game ticks into the first period, moved and shifted `k` times. The
hypothesis is translation invariance of the game tick on these levels; it is not proved for
any block, and for pistons it is not true of every level (see the top of this file). -/
theorem glide_for_ever {l : Level} {v : Pos} {period dc : ℕ} (hc : r.Glide l v period dc)
    (hinv : ∀ k, ∀ i < period, ∀ g, ∃ g',
      r.step (((fun a : Level => a.glide v period dc)^[k] (r.steps i l)).withRandom g) =
        ((fun a : Level => a.glide v period dc)^[k] (r.step (r.steps i l))).withRandom g')
    (k i : ℕ) (hi : i ≤ period) :
    ∃ g, r.steps (k * period + i) l =
      ((fun a : Level => a.glide v period dc)^[k] (r.steps i l)).withRandom g :=
  r.steps_upToRandom_of_map (fun a => a.glide v period dc)
    (fun a g => Level.glide_withRandom a g v period dc) hc hinv k i hi

/-- Under the hypothesis of `glide_for_ever`, the block at `p` at the game tick `i` of the
first period is at `p + k • v` at the game tick `i` of the period after `k` periods: the
machine travels for ever. -/
theorem blockAt_glide_for_ever {l : Level} {v : Pos} {period dc : ℕ}
    (hc : r.Glide l v period dc)
    (hinv : ∀ k, ∀ i < period, ∀ g, ∃ g',
      r.step (((fun a : Level => a.glide v period dc)^[k] (r.steps i l)).withRandom g) =
        ((fun a : Level => a.glide v period dc)^[k] (r.step (r.steps i l))).withRandom g')
    (k i : ℕ) (hi : i ≤ period) (p : Pos) :
    (r.steps (k * period + i) l).blockAt (p.offset (v.scale k)) = (r.steps i l).blockAt p := by
  obtain ⟨g, h⟩ := r.glide_for_ever hc hinv k i hi
  rw [h, Level.blockAt_withRandom]
  exact Level.blockAt_iterate_glide v period dc k _ p

end Rules

assert_standard_axioms PosMap.translate_apply
assert_standard_axioms Level.blockAt_translate
assert_standard_axioms Level.blockEntities_translate
assert_standard_axioms Level.Quiescent.translate
assert_standard_axioms Level.blockAt_iterate_glide
assert_standard_axioms Rules.step_translate_of_quiescent
assert_standard_axioms Rules.steps_translate_of_quiescent
assert_standard_axioms Rules.Glide.blockAt
assert_standard_axioms Rules.Glide.overflow
assert_standard_axioms Rules.glide_for_ever
assert_standard_axioms Rules.blockAt_glide_for_ever

end Redstone
