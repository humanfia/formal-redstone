module

public import RedstoneCore.Component.Dust
public import RedstoneCore.Component.Torch
public import RedstoneCore.Component.Simple
public import RedstoneCore.Component.Repeater
public import RedstoneCore.Component.Comparator
public import RedstoneCore.Component.Observer
public import RedstoneCore.Component.Lever
public import RedstoneCore.Component.Button
public import RedstoneCore.Component.Piston

/-!
# The rules of the game

The table that gives every block state of the subset its behaviour, by sending it to the
component that models it, and the game tick under these rules (`Level.step`).

Air, stone, quartz, glass, obsidian, slime and honey blocks, slabs that hold no water and glazed
terracotta react to nothing in the subset: their behaviour is `Behaviour.inert`.
-/

@[expose] public section

namespace Redstone

/-- The behaviour of a block state. -/
def blockBehaviour (b : Block) : Behaviour :=
  match b with
  | .plain .redstone_block => Component.Simple.behaviour b
  | .plain _ | .slab _ | .glazedTerracotta _ => Behaviour.inert b
  | .redstoneWire s => Component.Dust.behaviour s
  | .redstoneTorch _ | .redstoneWallTorch _ => Component.Torch.behaviour b
  | .repeater s => Component.Repeater.behaviour s
  | .comparator s => Component.Comparator.behaviour s
  | .observer s => Component.Observer.behaviour s
  | .pistonBase _ _ | .pistonHead _ | .movingPiston _ => Component.Piston.behaviour b
  | .lever s => Component.Lever.behaviour s
  | .button id s => Component.Button.behaviour id s
  | .target _ | .redstoneLamp _ | .dropper _ => Component.Simple.behaviour b

/-- The rules of the subset. -/
def rules : Rules where
  block := blockBehaviour

namespace Level

/-- The level after one game tick under `rules`; `none` when the tick leaves the subset. -/
def step (l : Level) : Option Level := rules.step l

/-- The level after `n` game ticks; `none` when one of them leaves the subset. -/
def steps (n : Nat) (l : Level) : Option Level := rules.steps n l

end Level

end Redstone
