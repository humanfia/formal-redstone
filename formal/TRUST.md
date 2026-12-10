# What the model is trusted for

Every theorem of this repository is about the Lean model `RedstoneCore` (and, in
`RedstoneTheorems`, about the interpretation `core` built from it), and is checked by Lean's
kernel. That such a theorem also says something about **Minecraft: Java Edition 26.3** rests on the assumptions below, and on nothing else. None of them is a Lean axiom; each
is a claim about the game, with the reason we believe it. The design they belong to is in
[DESIGN.md](DESIGN.md).

Throughout, *the subset* is what the model covers: the blocks of the palette
(`Redstone.BlockId`), no entities, the overworld. *Leaving the subset* is the failure of the
monad `Redstone.M` (`RedstoneCore.World.Level`, "Partiality"): `Level.step l = none`, or
`Level.input i l = none`.

## (S) Soundness of a step

For every level `l` of the subset:

* if `Level.step l = some l'`, then in the game, from the world that `l` stands for, one game tick
  (`ServerLevel.tick`) yields exactly the world that `l'` stands for;
* if `Level.input i l = some l'`, then in the game, from the world that `l` stands for, the action
  `i` between two game ticks (a block set or destroyed, as a command or a mechanism far away
  would do it; a lever pulled or a button pressed by the test harness) yields exactly the world that `l'` stands for.

"The world that `l` stands for" is compared on the state the model keeps: the block states, the
block entities of moving pistons and comparators, the scheduled block ticks (with their order and
priority), the pending block events, and the recent toggles of redstone torches. When the model
answers `none` it claims nothing: the game may do anything there.

This is the central assumption. It is supported by the conformance suite
([conformance/README.md](../../conformance/README.md)): small single-mechanism scenarios recorded on
the official 26.3 server, which the model must reproduce game tick by game tick wherever it
answers, and scenarios marked `expect: outOfSubset` that check the model refuses where it
should. The suite can show that (S) fails; it cannot prove that it holds. A component is only
as trustworthy as the scenarios that exercise it, which is why each scenario tests one
mechanism.

## (C) `Choice := Unit`

The specification lets the environment choose, at every game tick, what happens around a door
(the type `Choice` of the interpretation). In `core` that type is `Unit`: there is one choice,
"nothing happens". This is faithful because:

1. **No block of the palette reacts to entities.** The palette contains no pressure plate,
   tripwire, detector rail, sculk sensor, target hit by a projectile, or any other block whose
   state depends on an entity. The one candidate, the oak button (held down by an arrow), is only
   pressed by players in the subset, and its release tick finds no arrow. So the position of a
   player, or of any mob, does not enter the evolution of the blocks.
2. **A player in the hallway does not change what blocks do.** A piston that moves blocks into
   the space of a player pushes the player (`PistonMovingBlockEntity.moveCollidedEntities`), and a
   slime or honey block carries or drags them; none of this changes where the blocks go or when.
   The moving blocks are not stopped by entities.
3. **Environmental hazards are outside the rules' intent.** Lightning setting fire in the
   hallway, a mob breaking a block, an explosion: the community rules for piston doors do not
   require a door to survive them, and no door would (fire in the hallway alone makes it not
   clear). Fixing `Choice` to `Unit` writes down what the rules leave implicit; it does not
   weaken them.

## (D) Builds written directly, and drops

There are no players in the world. A build is a world written directly, as `/setblock` writes
it, and an activation is the use of its input device between two game ticks (`Input.use`, as the
game handles a click): the device itself (player input) or the device that feeds a repeater or
redstone dust on the input block (repeater input). The conformance suite tests `use` on levers
and buttons in both positions. Nothing is assumed about how a player could have built the door; the community rules ask
that a door does not need cheats to be built (§3.5), and this specification deliberately does not
ask that. What is claimed is (S): the door, once written, runs in the game as it runs in the
model.

"Written directly" means a world with nothing pending: no scheduled tick, block event or moving
block. In 26.3 this is what `/setblock … strict` writes (flags 2 | 816: no neighbour or shape
updates and no `onPlace`), block by block, or a structure placed without updates. The plain
`/setblock` sends neighbour updates after each block, so an observer or a component placed next
to a block written later may be left with a pending tick, which `Core.build` does not have.
Block entities that a block of the palette creates with the block (a comparator with output 0,
an empty dropper) are created by the model when they are first read (`Level.getBlockEntity`),
with the same contents.

A door at work forbids drops (`DropMode.forbid`, under which a drop leaves the subset): an item
in the hallway would be an entity the model does not have.

## (R) Randomness

The subset keeps no random number generator. The game draws from the level's generator while
blocks of the palette work, most visibly the pitch of the sound of a piston
(`PistonBaseBlock.triggerEvent`), and also while it runs the phases of a tick that do nothing in
the subset (the positions of random ticks, which hit no randomly ticking block, since none of the
palette ticks randomly: `RedstoneCore.Block.Attrs`). Nothing of the subset reads the generator: no
block of the palette has a random tick, a random delay, or a random outcome. So these draws
change the state of the generator only, which the subset does not observe. Leaving it out is
exact for the blocks.

## (L) Loaded chunks

The model treats every chunk of the overworld as loaded and ticking, with the default world
border (`RedstoneCore.World.Level`, `inBuildRegion`). This is faithful for a door in loaded, ticking
chunks (near a player, in the spawn chunks, or kept loaded by any other means).
A door that crosses into unloaded chunks is not what the specification measures.

## (T) No clock

A level has no game time (`RedstoneCore.World.Level`, "Time"). A scheduled tick stores how many game
ticks remain until it is due, a toggle of a redstone torch how long ago it happened, and the
order of the waiting scheduled ticks is renumbered at the end of every game tick. This is
faithful because no block of the palette reads the game time other than through these two:
`LevelTicks` compares a tick's due time with the current time, and
`RedstoneTorchBlock.isToggledTooFrequently` compares a toggle's time with the current time. Both
depend on differences of times only, which the model stores. The daylight cycle, the weather and
light are read by no block of the palette. As a consequence a circuit at rest is literally a fixed
point: `Level.step l = some l`.

## What does not transfer to the game

(S) is soundness, not completeness. When the model answers `none`, nothing is claimed; when it
answers, the game agrees. Hence:

* **Existence statements transfer.** "There is a door / a build / a schedule such that ... in
  `core`" (`Achievable`, `Attains`, the two open problems of `RedstoneTheorems`) implies the
  same in the game, under (S), (C), (D), (R), (L) and (T).
* **Universal statements over the environment transfer** when the universal is over what the
  model represents: `∀ cs : List Choice` is a statement about all environments, by (C).
* **Lower bounds do not transfer.** A statement that *no* door does better
  (`ExactMinimum`, `ExactFastest`, the `∀ u, ...` halves of the records) quantifies over the
  doors the subset can express and run. A door that uses a block outside the palette, an entity,
  or a mechanism on which the model answers `none` is not ruled out. Such a statement is a bound
  within the subset only, and must be read so.
* **`none` is not "impossible".** A design on which `core` leaves the subset is rejected by the
  specification (its states are `none`, so it neither fits nor works), but it may work in the
  game.

## Not assumptions about the model

The following are trusted as for any Lean development, and are not specific to this one: Lean's
kernel and the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and that the
definitions of `RedstoneSpecs` (`formal/RedstoneSpecs/`) say what the community rules for piston
doors say (their docstrings name what they leave out).
