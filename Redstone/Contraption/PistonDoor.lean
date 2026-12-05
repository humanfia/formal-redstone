import Redstone.Proof.Circuit

/-!
# Piston doors

What it means for a contraption to be a working piston door, and how large it is.

The executable verifier for regular semi-seamless 3×3 doors is documented in
`tools/door/README.md`. It measures the open layout and wiring and tests the claimed
contained volume with a solid surround, a clear hallway and an external input.

A `PistonDoor` is a level together with what one has to know to use it as a door: the block a
player uses to operate it (the *input*, a lever in every door of this project), the *doorway*
(a box of cells one block thick), the axis along which one walks through it, the block the
doorway is filled with when the door is closed, and how many game ticks opening and closing
take.

`PistonDoor.Works` says that the door does its job:

* the level it comes with is at rest, and the doorway is closed: every cell of the doorway holds
  the door block;
* using the input and waiting `openTicks` game ticks leaves the level at rest and *open*: no
  block of the whole level is left in the way through the doorway, neither in the doorway nor
  anywhere in front of it or behind it (`PistonDoor.IsOpen`). This is more than "the cells of
  the doorway are air": a door that pulls its blocks one cell back and leaves them, or the
  pistons that pulled them, in the corridor is not open;
* using the input again and waiting `closeTicks` game ticks leaves the level at rest with the
  blocks and block entities it started with (`Level.SameBlocks`), so the doorway is closed
  again and the door can be used again;
* the model reached none of its bounds on the way (`overflow = false`).

From `Works` it follows by the general theorem about levels at rest that the door stays open
for ever until the input is used, and stays closed for ever after it has closed
(`Works.stays_open`, `Works.stays_closed`).

`IsPistonDoor w h d` says that `d` works and that its doorway is `w` cells wide and `h` cells
high. The *volume* of a door (`PistonDoor.volume`) is the volume of the bounding box of every
cell that holds a block at some game tick of one opening and closing (`PistonDoor.trace`,
`Level.occupied`, `boundingVolume`). `minVolume w h` is the least volume of a working `w` by
`h` door, and `minVolume_le` says that every working door is an upper bound for it.

The doors proved to work are in `Redstone/Theorems/PistonDoor`: the simple 2×2 door with four
pistons (`Simple2x2.lean`), the flush 2×2 door with twelve (`Jeb2x2.lean`), a 1×2 and a 2×1
flush door (`Hidden1x2.lean`, `Hidden2x1.lean`), and two 3×3 doors (`Door3x3.lean`, in a box
of 462 blocks, and `Compact3x3.lean`, in a box of 200); doors, trapdoors and fence gates that
need no piston are in `LeverDoors.lean` (on a lever), `ButtonDoors.lean` (on a button),
`DoubleDoor.lean` (two doors on one line) and `Airlock.lean` (two doors that are never open
together), and the lemmas about them in `Redstone/Lemmas/Door.lean`. Each of these
levels is also a scenario recorded on the real server (`tests/scenarios/piston-door`), so
`lake test` checks the model on the very levels the theorems are about.

For the regular quartz 3×3 community category, see `Contraption/SemiSeamless3x3.lean`.
It specifies the two entity policies, contained volume and an unrestricted number of uses.

## What is not here, and what is not yet proved

* **For ever.** `Works` says that one opening and closing brings back the blocks. The level
  after it differs from the first in its clocks, the counter that orders scheduled ticks and
  the random number generator, and that the second opening goes like the first is true only
  because the pistons, repeaters, torches and dust of these doors do not read them. That is not
  proved for any component (it is the same gap as in `Rules.periodic_of_shiftInvariant`), so
  "works for ever" is not a theorem here. `Theorems/PistonDoor/Simple2x2.lean` proves a second
  round trip by evaluation.
* **Nothing but pistons is asked for.** The definition does not say what the door is made of.
  A contraption that empties the doorway by other means and fills it again would count; none
  is known to the model without entities.
* **Lower bounds, and the least volume of a 3×3 door.** `minVolume` is defined, and bounded
  above by the doors proved in `Redstone/Theorems/PistonDoor`. A lower bound needs an argument
  about every level, and none is proved. The smaller of the two 3×3 doors proved here
  (`Compact3x3.lean`, `minVolume 3 3 ≤ 200`) is a design of this repository, built on two
  sticky sheets and a double piston extender; no published compact design of the community is
  proved, and the doors built for size are smaller still.
* **Doors that need an entity**: a door opened by a pressure plate under a player or a mob, a
  door reset by a minecart, a door blown open by TNT. An entity moves in `Float`, which the
  kernel cannot evaluate, so these are out of reach of the method (`Redstone/Proof/README.md`).
* **Doors behind longer circuits.** `ButtonDoors.lean`, `DoubleDoor.lean` and `Airlock.lean`
  follow doors, trapdoors and fence gates game tick by game tick behind a button, a line of
  dust, and a torch with a repeater. A door behind a longer delay line, a combination lock or
  a T flip-flop is not proved; each is one more level of the same kind.

`Level.occupied` and `Level.SameBlocks` are in `Redstone/Proof/Build.lean`.
-/

namespace Redstone

namespace Contraption

/-- The least and the greatest of the numbers `lo`, `hi` and those of the list.

It is written with a comparison at every step, and not as two folds with `min` and `max`, so
that the kernel settles each step before it takes the next: a fold would leave it a chain of
pending `min`s as long as the list. -/
def bounds : List ℤ → ℤ → ℤ → ℤ × ℤ
  | [], lo, hi => (lo, hi)
  | v :: vs, lo, hi =>
    if v < lo then bounds vs v hi else if hi < v then bounds vs lo v else bounds vs lo hi

/-- The length of the interval the numbers of the list span, both ends counted; zero for the
empty list. -/
def span : List ℤ → ℕ
  | [] => 0
  | v :: vs => ((bounds vs v v).2 - (bounds vs v v).1 + 1).toNat

/-- `bounds` gives the least and the greatest. -/
theorem bounds_spec (vs : List ℤ) (lo hi : ℤ) (h : lo ≤ hi) :
    (bounds vs lo hi).1 ≤ lo ∧ hi ≤ (bounds vs lo hi).2 ∧
      (bounds vs lo hi).1 ≤ (bounds vs lo hi).2 ∧
      ∀ v ∈ vs, (bounds vs lo hi).1 ≤ v ∧ v ≤ (bounds vs lo hi).2 := by
  induction vs generalizing lo hi with
  | nil => simp [bounds, h]
  | cons v vs ih =>
    rw [bounds]
    split
    · next hv =>
      obtain ⟨h1, h2, h3, h4⟩ := ih v hi (by omega)
      refine ⟨by omega, h2, h3, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨h1, by omega⟩
      · exact h4 u hu
    · split
      · next hv hv' =>
        obtain ⟨h1, h2, h3, h4⟩ := ih lo v (by omega)
        refine ⟨h1, by omega, h3, fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨by omega, h2⟩
        · exact h4 u hu
      · next hv hv' =>
        obtain ⟨h1, h2, h3, h4⟩ := ih lo hi h
        refine ⟨h1, h2, h3, fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨by omega, by omega⟩
        · exact h4 u hu

assert_standard_axioms bounds_spec

/-- Any two numbers of a list are less than its span apart. -/
theorem lt_span {vs : List ℤ} {u v : ℤ} (hu : u ∈ vs) (hv : v ∈ vs) : u - v < span vs := by
  cases vs with
  | nil => simp at hu
  | cons w ws =>
    obtain ⟨h1, h2, h3, h4⟩ := bounds_spec ws w w le_rfl
    have key : ∀ x ∈ w :: ws, (bounds ws w w).1 ≤ x ∧ x ≤ (bounds ws w w).2 := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h1, h2⟩
      · exact h4 x hx
    have a := key u hu
    have b := key v hv
    simp only [span]
    omega

assert_standard_axioms lt_span

/-- The volume of the smallest box that holds all the positions. -/
def boundingVolume (ps : List Pos) : ℕ :=
  span (ps.map (·.x)) * span (ps.map (·.y)) * span (ps.map (·.z))

/-- The coordinate of a position along an axis. -/
def coord (p : Pos) : Axis → ℤ
  | .x => p.x
  | .y => p.y
  | .z => p.z

/-- A door: a level, the block that operates it, its doorway, and its timing. Whether it works
is `PistonDoor.Works`. -/
structure PistonDoor where
  /-- The contraption, closed and at rest. -/
  level : Level
  /-- The block a player uses to open and to close the door. -/
  input : Pos
  /-- The face of the input the player clicks. -/
  face : Direction
  /-- The corner of the doorway with the least coordinates. -/
  lo : Pos
  /-- The corner of the doorway with the greatest coordinates. -/
  hi : Pos
  /-- The axis along which one walks through the doorway. The doorway is one block thick in
  this direction. -/
  through : Axis
  /-- The block every cell of the doorway holds when the door is closed. -/
  door : Block
  /-- The number of game ticks from using the input until the door is open and at rest. -/
  openTicks : ℕ
  /-- The number of game ticks from using the input again until the door is closed and at
  rest. -/
  closeTicks : ℕ

namespace PistonDoor

variable (d : PistonDoor)

/-- The integers from `a` to `b`. -/
def fromTo (a b : ℤ) : List ℤ := (List.range (b - a + 1).toNat).map fun (i : ℕ) => a + (i : ℤ)

/-- The cells of the doorway: the box with corners `lo` and `hi`. -/
def doorway : List Pos :=
  (fromTo d.lo.x d.hi.x).flatMap fun x => (fromTo d.lo.y d.hi.y).flatMap fun y =>
    (fromTo d.lo.z d.hi.z).map fun z => ⟨x, y, z⟩

/-- The position lies in the way through the doorway: in the doorway, or straight in front of
it or behind it at any distance. -/
def inPassage (p : Pos) : Bool :=
  [Axis.x, Axis.y, Axis.z].all fun a =>
    a == d.through || (decide (coord d.lo a ≤ coord p a) && decide (coord p a ≤ coord d.hi a))

/-- The width and the height of the doorway: its extent along the two axes across the way
through, the horizontal one first (for a doorway in a floor, `x` and then `z`). -/
def size : ℕ × ℕ :=
  let e (a : Axis) : ℕ := (coord d.hi a - coord d.lo a + 1).toNat
  match d.through with
  | .x => (e .z, e .y)
  | .y => (e .x, e .z)
  | .z => (e .x, e .y)

/-- The doorway is a box one block thick along the way through it. -/
def WellFormed : Prop :=
  d.lo.x ≤ d.hi.x ∧ d.lo.y ≤ d.hi.y ∧ d.lo.z ≤ d.hi.z ∧ coord d.lo d.through = coord d.hi d.through

instance : Decidable d.WellFormed := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The door is closed in the level `l`: every cell of the doorway holds the door block. -/
def IsClosed (l : Level) : Prop := ∀ p ∈ d.doorway, l.blockAt p = d.door

instance (l : Level) : Decidable (d.IsClosed l) := inferInstanceAs (Decidable (∀ p ∈ _, _))

/-- The door is open in the level `l`: no cell in the way through the doorway holds a block. -/
def IsOpen (l : Level) : Prop := ∀ p, d.inPassage p = true → l.blockAt p = .AIR

/-- The test for `IsOpen` that can be evaluated: none of the finitely many cells of the level
that hold a block lies in the way. -/
def isOpen (l : Level) : Bool := l.occupied.all fun p => !d.inPassage p

theorem isOpen_iff (l : Level) : d.isOpen l = true ↔ d.IsOpen l := by
  constructor
  · intro h p hp
    by_contra hne
    have := List.all_eq_true.1 h p (Level.mem_occupied.2 hne)
    simp [hp] at this
  · intro h
    refine List.all_eq_true.2 fun p hp => ?_
    by_contra hin
    exact Level.mem_occupied.1 hp (h p (by simpa using hin))

assert_standard_axioms isOpen_iff

instance (l : Level) : Decidable (d.IsOpen l) := decidable_of_iff _ (d.isOpen_iff l)

/-- The input is used, and then `n` game ticks pass. For `n = 0` the schedule is empty and the
input is not used; a door that works has `openTicks` and `closeTicks` positive
(`Works.openTicks_pos`, `Works.closeTicks_pos`). -/
def toggle (n : ℕ) : Schedule := .first [.use d.input d.face] n

/-- One opening and one closing: the input is used, `openTicks` game ticks pass, the input is
used again, and `closeTicks` game ticks pass. -/
def cycle : Schedule := d.toggle d.openTicks ++ d.toggle d.closeTicks

/-- The level after the door has been opened. -/
def opened : Level := rules.runSchedule (d.toggle d.openTicks) d.level

/-- The level after the door has been opened and closed again. -/
def closedAgain : Level := rules.runSchedule (d.toggle d.closeTicks) d.opened

theorem length_toggle (n : ℕ) : (d.toggle n).length = n := by
  cases n <;> simp [toggle, Schedule.first, Schedule.idle]

assert_standard_axioms length_toggle

theorem length_cycle : d.cycle.length = d.openTicks + d.closeTicks := by
  simp [cycle, length_toggle]

assert_standard_axioms length_cycle

/-- The opened level is the level after the first `openTicks` game ticks of the cycle. -/
theorem opened_eq : d.opened = rules.runSchedule (d.cycle.take d.openTicks) d.level := by
  rw [cycle, List.take_left' (d.length_toggle _), opened]

assert_standard_axioms opened_eq

/-- The level after opening and closing is the level after the cycle. -/
theorem closedAgain_eq : d.closedAgain = rules.runSchedule d.cycle d.level := by
  rw [cycle, Rules.runSchedule_append, closedAgain, opened]

assert_standard_axioms closedAgain_eq

/-- **The door works**: closed and at rest; open and at rest `openTicks` game ticks after the
input is used; and `closeTicks` game ticks after it is used again, at rest with the blocks it
started with. -/
structure Works : Prop where
  /-- The doorway is a box one block thick. -/
  wellFormed : d.WellFormed
  /-- The input is not in the way. -/
  input_outside : d.inPassage d.input = false
  /-- The door block is a block. -/
  door_ne_air : d.door ≠ .AIR
  /-- The level is at rest. -/
  rest : d.level.Quiescent
  /-- The doorway is closed. -/
  closed : d.IsClosed d.level
  /-- After opening, nothing is left in the way. -/
  opens : d.IsOpen d.opened
  /-- After opening, the level is at rest. -/
  opened_rest : d.opened.Quiescent
  /-- Opening reached no bound of the model. -/
  opened_ok : d.opened.overflow = false
  /-- After closing, the blocks and block entities are those of the start. -/
  returns : d.closedAgain.SameBlocks d.level
  /-- After closing, the level is at rest. -/
  closed_rest : d.closedAgain.Quiescent
  /-- Closing reached no bound of the model. -/
  closed_ok : d.closedAgain.overflow = false

namespace Works

variable {d}

/-- After closing, the doorway is closed again. -/
theorem closes (h : d.Works) : d.IsClosed d.closedAgain := fun p hp => by
  rw [h.returns.blockAt_eq, h.closed p hp]

assert_standard_axioms closes

/-- **An opened door stays open**: as long as the input is not used, nothing comes into the
way, however many game ticks pass. -/
theorem stays_open (h : d.Works) (n : ℕ) : d.IsOpen (rules.steps n d.opened) := fun p hp => by
  rw [rules.blockAt_steps_of_quiescent h.opened_rest, h.opens p hp]

assert_standard_axioms stays_open

/-- **A closed door stays closed**, before it is first used. -/
theorem stays_closed (h : d.Works) (n : ℕ) : d.IsClosed (rules.steps n d.level) := fun p hp => by
  rw [rules.blockAt_steps_of_quiescent h.rest, h.closed p hp]

assert_standard_axioms stays_closed

/-- A door that has been opened and closed stays closed. -/
theorem stays_closed_again (h : d.Works) (n : ℕ) :
    d.IsClosed (rules.steps n d.closedAgain) := fun p hp => by
  rw [rules.blockAt_steps_of_quiescent h.closed_rest, h.closes p hp]

assert_standard_axioms stays_closed_again

/-- A level in which the doorway of a working door is closed is not one in which it is open. -/
theorem not_isOpen_of_isClosed (h : d.Works) {l : Level} (hc : d.IsClosed l) : ¬ d.IsOpen l := by
  intro ho
  obtain ⟨hx, hy, hz, ht⟩ := h.wellFormed
  have hmem : d.lo ∈ d.doorway := by
    have mem (a b : ℤ) (hab : a ≤ b) : a ∈ fromTo a b := by
      have hpos : 0 < (b - a + 1).toNat := by omega
      unfold fromTo
      exact List.mem_map.2 ⟨(0 : ℕ), List.mem_range.2 hpos, by simp⟩
    exact List.mem_flatMap.2 ⟨_, mem _ _ hx, List.mem_flatMap.2 ⟨_, mem _ _ hy,
      List.mem_map.2 ⟨_, mem _ _ hz, rfl⟩⟩⟩
  have hin : d.inPassage d.lo = true := by simp [inPassage, coord, hx, hy, hz]
  exact h.door_ne_air ((hc _ hmem).symm.trans (ho _ hin))

assert_standard_axioms not_isOpen_of_isClosed

/-- A closed door is not open: the two states of a working door differ. -/
theorem not_isOpen_level (h : d.Works) : ¬ d.IsOpen d.level := h.not_isOpen_of_isClosed h.closed

assert_standard_axioms not_isOpen_level

/-- Opening a working door takes at least one game tick: the input has to be used. -/
theorem openTicks_pos (h : d.Works) : 0 < d.openTicks := by
  rcases Nat.eq_zero_or_pos d.openTicks with h0 | h0
  · have ho := h.opens
    rw [opened, h0] at ho
    exact absurd ho h.not_isOpen_level
  · exact h0

assert_standard_axioms openTicks_pos

/-- Closing a working door takes at least one game tick: the input has to be used again. -/
theorem closeTicks_pos (h : d.Works) : 0 < d.closeTicks := by
  rcases Nat.eq_zero_or_pos d.closeTicks with h0 | h0
  · have hc := h.closes
    rw [closedAgain, h0] at hc
    exact absurd h.opens (h.not_isOpen_of_isClosed hc)
  · exact h0

assert_standard_axioms closeTicks_pos

end Works

/-- `d` is a working door whose doorway is `w` cells wide and `h` cells high. -/
def IsPistonDoor (w h : ℕ) (d : PistonDoor) : Prop := d.size = (w, h) ∧ d.Works

/-! ### The size of a door -/

/-- The levels of one opening and closing: the level the door comes with, and the level after
each game tick of the cycle. -/
def trace : List Level :=
  (List.range (d.cycle.length + 1)).map fun k => rules.runSchedule (d.cycle.take k) d.level

/-- The trace is the list `ls`, if `ls` has the level after `k` game ticks at index `k`. -/
theorem trace_eq_of (ls : List Level) (hlen : ls.length = d.cycle.length + 1)
    (h : ∀ k (hk : k < ls.length), rules.runSchedule (d.cycle.take k) d.level = ls[k]) :
    d.trace = ls := by
  refine List.ext_getElem (by simp [trace, hlen]) fun k hk hk' => ?_
  simp [trace, h k hk']

assert_standard_axioms trace_eq_of

/-- **The volume of a door**: the volume of the bounding box of every cell that holds a block
at some game tick of one opening and closing. -/
def volume : ℕ := boundingVolume (d.trace.flatMap Level.occupied)

end PistonDoor

/-- The least volume of a working door with a doorway `w` cells wide and `h` cells high (zero
if there is none). -/
noncomputable def minVolume (w h : ℕ) : ℕ :=
  sInf {v | ∃ d : PistonDoor, d.IsPistonDoor w h ∧ d.volume = v}

/-- Every working door bounds the least volume from above. -/
theorem minVolume_le {w h : ℕ} {d : PistonDoor} (hd : d.IsPistonDoor w h) :
    minVolume w h ≤ d.volume :=
  Nat.sInf_le ⟨d, hd, rfl⟩

assert_standard_axioms minVolume_le

end Contraption

end Redstone
