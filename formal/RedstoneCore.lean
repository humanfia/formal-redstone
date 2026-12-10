import RedstoneCore.Basic.Box
import RedstoneCore.Basic.Direction
import RedstoneCore.Basic.Iterate
import RedstoneCore.Basic.Pos
import RedstoneCore.Basic.PosMap
import RedstoneCore.Basic.Signal
import RedstoneCore.Block.Attrs
import RedstoneCore.Block.Entity
import RedstoneCore.Block.Props
import RedstoneCore.Block.State
import RedstoneCore.Component.Button
import RedstoneCore.Component.Comparator
import RedstoneCore.Component.Diode
import RedstoneCore.Component.Dust
import RedstoneCore.Component.Lever
import RedstoneCore.Component.Observer
import RedstoneCore.Component.Piston
import RedstoneCore.Component.Repeater
import RedstoneCore.Component.Simple
import RedstoneCore.Component.Torch
import RedstoneCore.Game.Basic
import RedstoneCore.Game.Core
import RedstoneCore.Mechanics.Behaviour
import RedstoneCore.Mechanics.Dispatch
import RedstoneCore.Mechanics.Input
import RedstoneCore.Mechanics.PistonMotion
import RedstoneCore.Mechanics.Power
import RedstoneCore.Mechanics.Tick
import RedstoneCore.Mechanics.Update
import RedstoneCore.World.Basic
import RedstoneCore.World.Level

/-!
# The redstone system

Every module of the library `RedstoneCore`: the model of the game (`Basic`, `Block`, `World`,
`Mechanics`, `Component`) and `core`, the interpretation of the game built from it (`Game`). It
depends on Lean alone. `lake test` checks that no module is missing here (`RedstoneTest/Axioms.lean`).
-/
