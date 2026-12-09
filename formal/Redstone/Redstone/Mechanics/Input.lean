module

public import Redstone.Mechanics.Dispatch
public import Redstone.Component.Place

/-!
# Inputs

What reaches the world from outside between two game ticks: a player using a block, placing or
breaking one, or a block being set or destroyed by the test harness. These are the actions of
the scenarios that the test harness plays on the real server (`conformance/data/FORMAT.md`), and
the inputs of the circuits that the specifications talk about.

A `Schedule` says which inputs arrive before which tick. `Rules.runSchedule` plays it: the
inputs of a tick are applied in order, then the game tick runs, exactly as the harness does.
-/

@[expose] public section

namespace Redstone

/-- An action on the world from outside. -/
inductive Input
  /-- A player uses the block at `p` with an empty hand on the face `face`
  (`BlockState.useWithoutItem`). -/
  | use (p : Pos) (face : Direction)
  /-- `Level.setBlock(p, b, flags)`: the harness sets a block. -/
  | set (p : Pos) (b : Block) (flags : Nat := UpdateFlag.all)
  /-- `Level.destroyBlock(p, drop)`: the harness destroys a block. -/
  | destroy (p : Pos) (drop : Bool := false)
  /-- A survival player places a block (`Component.Place.place`). -/
  | place (a : PlaceAction)
  /-- A survival player breaks the block at `p` (`Component.Place.playerBreak`). -/
  | «break» (p : Pos)
  deriving Repr

namespace Input

/-- Applies an input to the level. -/
def apply : Input → M Unit
  | .use p face => discard <| Level.useWithoutItem p face
  | .set p b flags => discard <| Level.setBlock p b flags
  | .destroy p drop => discard <| Level.destroyBlock p drop
  | .place a => discard <| Component.Place.place a
  | .«break» p => discard <| Component.Place.playerBreak p

end Input

/-- The inputs of a run: entry `t` of the list holds the inputs that arrive before game tick
`t + 1`, in order. -/
abbrev Schedule := List (List Input)

namespace Schedule

/-- `n` game ticks without input. -/
def idle (n : Nat) : Schedule := List.replicate n []

/-- `n` game ticks, with the inputs `is` before the first of them. -/
def first (is : List Input) (n : Nat := 1) : Schedule :=
  match n with
  | 0 => []
  | n + 1 => is :: idle n

end Schedule

namespace Level

/-- The level after an input; `none` when it leaves the subset. -/
def input (i : Input) (l : Level) : Option Level := (rules.run i.apply l).map (·.2)

/-- The level after the inputs, in order. -/
def inputs (is : List Input) (l : Level) : Option Level :=
  is.foldlM (fun l i => l.input i) l

/-- Plays a schedule: before each game tick, its inputs. -/
def runSchedule : Schedule → Level → Option Level
  | [], l => some l
  | is :: rest, l => (l.inputs is >>= Level.step) >>= runSchedule rest

end Level

end Redstone
