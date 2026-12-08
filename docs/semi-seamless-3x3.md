# Regular semi-seamless 3×3 piston doors in Java Edition 26.3

The community rules define SEMI in §2.1.4, NO ENTITIES in §2.1.6, record eligibility in §3 and measured circuitry in §4.2. This benchmark fixes the regular vertical doorway, quartz panel and lining, and the contained volume filled with ordinary conducting stone. A direction and location may be chosen. [Community rules](https://docs.google.com/document/d/1kDNXIvQ8uAMU5qRFXIk6nLxbVliIjcMu1MjHjLJrRH4/mobilebasic)

## Specification

`Redstone.Spec.SemiSeamless3x3` (`Redstone/Spec/SemiSeamless3x3.lean`) defines the following, and `Redstone.Problems.SemiSeamless3x3` (`Redstone/Problems/SemiSeamless3x3.lean`) states the records.

| Declaration | Meaning |
|---|---|
| `Appears` | Open passage air, with all four quartz strips throughout the tunnel. Closed panel of nine quartz blocks and clear quartz-lined front approach. The closed rear and appearance during movement are unrestricted. |
| `EntityPolicy.admits` | In the open category the mechanism can use entities and passengers. Under NO ENTITIES the two world-entity exceptions are dropped items and falling blocks. Block entities, including inventories, are available under both policies. |
| `Constructible` | A finite construction history in the same survival Overworld. Reproducible survival-obtainable states can occur. Creative placement of an otherwise unobtainable state supplies no construction history. |
| `Works` | One activation, a history-independent finite deadline in each direction, actual quartz transport at every panel position and a stable endpoint. The endpoint supports any further waiting and operation. The actual game state carries stocks, entity positions, pending work and RNG across uses. |
| `Fits`, `Exterior`, `Admissible` | Run the same open installation both ordinarily and surrounded by stone. The box contains swept circuitry, required entity extents and mounting support. It can exclude fixed quartz frame and the device. The tunnel stays accessible. The Lean specification models the source document’s hand-placeable float sections and one-block lining exception. The executable benchmark uses a stricter scoring rule. It counts significant entity overlap with the lining even when the enclosed door works. |
| `Built` | The part of `Admissible` that concerns one survival build and its deadlines. The speed statements time the build it names. |
| `ExactMinimum g std pol n` | The least attainable contained volume is `n` blocks, for a fixed game interpretation `g`, input standard and entity policy. This is the statement for an arbitrary interpretation. |
| `vanilla` (in `Problems`) | The interpretation of the real game that the records are about. A placeholder: its definition is missing. |
| `allowed55`, `noEntities56` (in `Problems`) | Theorems about `vanilla` with the `.record` standard: the least contained volume is 55 blocks with entities and 56 blocks without. Their proofs are missing. Both await constructions and lower bounds. |

A stationary floor outside a 5-high mechanism leaves the height at five; the geometry lemma `floor55` checks all three floor cells. Moving slime or honey that sticks to the fill may need a larger successful cavity. External power and block updates from the fill are part of the physical run. The ordinary and contained runs use a single volume throughout all openings, closings and waits.

The benchmark input convention accepts the original lever, stone button or wooden button on its constant support. The record convention also quantifies over a repeater drive at the same port. `ExactMinimum` takes the convention explicitly. The theorems `allowed55` and `noEntities56` are the source document’s record titles, so they use `.record`. The same values under the community input-bug convention are `ExactMinimum vanilla .benchmark .allowed 55` and `ExactMinimum vanilla .benchmark .noEntities 56`; these are not stated as theorems. This distinction matters if an input bug prevents remote activation. The caller never changes the device type or supplies mid-cycle actions.

## Proof boundary

`Java26_3` is an explicit semantic parameter shared by **every** candidate and both quantifiers in `ExactMinimum`. Bind it to the same vanilla rules, state projection and choice space in the upper- and lower-bound proofs. The record theorems bind it to `vanilla`. A theorem about every interpretation would be false, because an interpretation in which nothing can be built has no admissible door. **`vanilla` is not constructed yet, and `allowed55`, `noEntities56` and `fastest_noEntities` are not proved.** The definition and the three proofs are written `sorry`, so Lean accepts the four declarations with a warning and they depend on the axiom `sorryAx`. Before `vanilla` is defined, only what holds in every interpretation can be proved about it. The classifying predicates and volume calculation are Lean definitions. The interpretation supplies the following physical observations.

- A survival starting world, legal build actions, and the exterior replacement used for the containment test. The replacement preserves the initial mechanism and its stocks, motion and passengers.
- A game tick with either one activation or no activation, covering legal environmental variation, elapsed game time, player movement in the hallway, and external triggers of susceptible components. A legal choice cannot feed or repair the door. Both direct and repeater activation have the vanilla timing of the device.
- Observable intermediate states and successful piston transfers, including a transfer completed within a single tick. A state projection includes every mechanism entity, including newly spawned entities and passengers, and its effective collision/visibility in the passage. The projection supplies pose-dependent hitboxes, visibility, effective player collision, survival placement at floated cells, and which blocks are actually part of the wiring. The specification computes the hitbox intersections and tests the surrounding layer.

`View.ofLevel` reads the repository model's block states, entity identifiers and physical face support. `resolvedTransport` uses the same source states and move list as the piston engine. `direct_run_of_simulation` reduces agreement of a complete ordinary direct-input run with `rules.runSchedule` to a one-tick simulation on a related pair of states. The executable model omits parts of vanilla survival construction, mob AI, riding and entity observations. A whole-game interpretation/refinement for these operations is still a proof obligation. Selecting arbitrary callback implementations or proving an exclusion over a limited block palette cannot settle the Minecraft record. The Java verifier can supply finite operational evidence for a witness. The Lean specification decodes transport from actual moving-piston block-entity registrations, using their destination, source flag, movement direction and carried state.

`Works.ready_of_history` proves endpoint closure for any finite input history. Internally circulating items, multiple equivalent stable configurations or a counter running through several cycles are permitted. `Works.some_round_preserves_stock` proves that no natural-valued stock can strictly decrease on every ordinary round trip of a working door. `minimum_iff` and `proposed_iff` expose the attained witness and the exclusion of **every smaller** qualifying box, and `allowed_le_restricted` compares the two minima once attained. These three are proved for every interpretation `g` and either input standard; `proposed_iff` is about `ExactMinimum g s .allowed 55 ∧ ExactMinimum g s .noEntities 56`.

## Speed

`Redstone/Spec/SemiSeamless3x3Speed.lean` defines the speed category of §4.3 (FASTEST) for the same doors. The rule counts game ticks from a repeater input and compares doors rank by rank.

| Rank | Rule | Field of `Times` | Deadline in `Timed` |
|---|---|---|---|
| 1 | Opening time | `opening` | From a closed door, the passage is air and free of entities, and stays so (`SettledBy` for `Clear`). |
| 2 | Opening visible time | `openingVisible` | From a closed door, the hallway appears opened, walls included (`SettledBy` for `Appears d b .opened`). |
| 3 | Closing time | `closing` | From an open door, the nine panel cells hold their door block (`SettledBy` for `Shut`). Moving piston heads do not count. |
| 4 | Closing visible time | `closingVisible` | From an open door, the hallway appears closed from the front (`SettledBy` for `Appears d b .closed`). |
| 5 | Opening reset time | `openingRearm` | From a closed door, a second input in any later tick closes the door again (`RearmedBy`). |
| 6 | Closing reset time | `closingRearm` | From an open door, a second input in any later tick opens the door again (`RearmedBy`). |

A deadline `n` stands for the tick of the activation and `n` more game ticks, as in `Works.toggle`. All six are measured with the repeater harness on the ordinary installation, from every state of the door's invariant `ready` and for every legal environment choice. "Closes the door again" means that the operation ends in `ready` within the door's own deadline `bound`: the door remains functional. Ranks 5 and 6 are kept as the tick after which the door can be operated again. The rule's reset times are the differences `Times.openingReset` and `Times.closingReset`, which can be negative. `Times.rank_le_iff` proves that both give the same lexicographic order.

| Declaration | Meaning |
|---|---|
| `Attains g std pol t` | Some `Admissible` door has a build (`Built`) that works with a repeater and is `Timed` by `t`. |
| `ExactFastest g std pol t` | `t` is attained, and no door attains a tuple that is smaller in the lexicographic order `Times.rank`, rank 1 first. This is the statement for an arbitrary interpretation. |
| `fastest_noEntities` (in `Problems/SemiSeamless3x3Speed.lean`) | A theorem about `vanilla` with the `.record` standard and NO ENTITIES: some `t` is `ExactFastest`. Its proof is missing. |

**`fastest_noEntities` names no record value.** The lexicographic order on six natural numbers is a well-order, and every working door has all six deadlines (`Works.timed`). So `exists_exactFastest_iff` proves that a fastest tuple exists with the record standard exactly when some door is admissible, and `fastest_noEntities` follows from `noEntities56`. The record itself is `ExactFastest vanilla .record .noEntities t` for the tuple `t` of the fastest door, which is not written down. `ExactFastest.unique` proves that there is at most one such tuple.

The statement departs from the rule in the following places; the head of `SemiSeamless3x3Speed.lean` has the details under "What is not".

- Rank 1 reads block states. A block that leaves the passage sideways leaves air behind in the tick in which it starts to move, so it stops counting up to two game ticks before the end of its movement, which is where the rule stops the clock. Rank 1 also waits for entities to leave the passage, and the rule speaks of blocks only.
- For a door whose timing varies, the rule takes the slowest time rank by rank among the runs that have the earlier ranks' times. Here every rank is the slowest time over all runs from rest, which is never smaller.
- The operation that an early input starts is not timed, and the box and the entity policy (`Fits`) are not tested on it. It only has to end in `ready` within `bound`. A door that is slower for a while after each use keeps its times from rest together with a short reset time.
- Ties are broken in the rule by completion date, which is not expressed.
- The rule names ranks 4 and 6 without defining them. They are read as mirror images of ranks 2 and 5.
- Visibility is what `Appears` tests, so a movement behind the walls that shows through them is not counted.
- A deadline `n` may differ from `n` game ticks of the rule by a constant, the same for every door, which depends on where the activation falls within its tick.

## Source and version checks

The last upstream first-parent commit before **2 December 2026, 07:50 Hong Kong** was `3e845791def35a2b520fa136749e562bb3c522ea`. The generic `PistonDoor` (then `Contraption.PistonDoor`, now `Spec.PistonDoor`) entered in PR 73. Its working-door predicate observes one round trip and equality of blocks, and its bounding box covers every occupied cell in the sampled trace. The earlier circuit theorems keep their original meaning. [Upstream snapshot](https://github.com/humanfia/redstone-formalization/tree/3e845791def35a2b520fa136749e562bb3c522ea) · [Original door definitions](https://github.com/humanfia/redstone-formalization/pull/73)

On the official 26.3 dedicated server bundle (SHA-1 `33680f5f2ac32864d6d7cf5e56a705fdb3e05f4c`), `PistonBaseBlock.isPushable` tests both build height and the world border **before** its air fast path. `WorldBorder.isWithinBounds(BlockPos)` checks the integral x and z against two half-open intervals. The model now checks the default Overworld range from −29,999,984 inclusive to 29,999,984 exclusive. The freely translatable interior lemmas use the corresponding position hypothesis when necessary. Configurable and moving borders remain outside the supported engine.

Build the declarations with

```sh
lake build +Redstone.Theorems.PistonDoor.SemiSeamlessMinimum +Redstone.Problems.SemiSeamless3x3Speed +Redstone.Lemmas.PistonMotion
```
