module

public import Redstone.Mechanics.Update
public import Redstone.Component.Weathering
public import Redstone.Basic.Iterate

/-!
# Random ticks

`ServerChunkCache.tickChunks` with `ServerLevel.tickChunk`: in every game tick, for every
ticking chunk in turn, the game

1. draws `random_tick_speed` times `nextInt(48)` from the level's random number generator and,
   on a zero, picks a column of the chunk with `getBlockRandomPos` for the precipitation
   (`tickPrecipitation`: ice and snow forming, cauldrons filling);
2. goes through the sections of the chunk from the bottom, and gives every section that holds a
   randomly ticking block `random_tick_speed` random ticks: a position drawn with
   `getBlockRandomPos` (which advances `Level.randValue`, a generator of its own), then
   `randomTick` of the block there if it `isRandomlyTicking`, then `randomTick` of its fluid.

The phase runs between the fluid ticks and the block events (`Level.tick`). With the game rule
at zero it does nothing at all (`Level.tickChunks_of_speed_zero`): nothing is drawn.

## The chunks, and their order

What a random tick does depends on what the generators gave to the chunks ticked before, so
the model has to know which chunks tick and in which order, although it has no chunks
otherwise. The game goes through `DistanceManager.simulationChunkTracker.chunks`, a fastutil
`Long2ByteOpenHashMap` from packed chunk positions to ticket levels, in the order of its table
(`forEachEntityTickingChunk`), and that order depends on how the table was filled.

The model takes the world of the test harness (`conformance/data/FORMAT.md`): the chunks with x and
z from -8 to 15 are force-loaded once, in the order of the two nested loops, x outside. Every
`ServerLevel.setChunkForced` puts the chunk into the table with level 31 and then its eight
neighbours with level 32 where they are not in it yet (`ChunkTracker`, run by the `getChunk`
that follows the ticket). `ChunkTable` is the hash table with the insertion and the growth of
fastutil, `harnessTable` the table filled this way, and `tickingChunks` its entries of level
31 in the order of the game's iteration. The result was compared with the table of a running
server, entry by entry (676 entries in 1024 slots), and the recorded scenarios of
`conformance/data/scenarios/random-tick` that span several chunks depend on it.

A level with other loaded chunks, or loaded in another order, ticks in another order; the model
cannot express that (there is no such field in `Level`).

## What ticks

The blocks that can get a random tick are those inside `Level.randomTickBox`; a chunk that does
not meet the box only draws. The sections are those of the overworld, y from -64 to 319. When
the box reaches beyond the ticking chunks, or a position drawn outside the box holds a block
that would get a random tick, `Level.overflow` is set.

A block's random tick is `Component.Weathering.randomTick` for copper (by block id), and the
`randomTick` of its behaviour for every other block. A block that gets random ticks in the game
and whose behaviour defines none sets `Level.overflow` (`Behaviour.inert`).

## Compiled code and proofs

The draws for the precipitation (`iceAndSnow`) are what a scenario with a high speed spends
its time on, so compiled code computes them on 64-bit words (`iceAndSnowFast`), and the
definition the proofs see works on natural numbers (`iceAndSnowRef`, the generator of
`Redstone.Basic.Random`). The two are proved equal for every speed and every state of the
generators (`iceAndSnow_eq_fast`), and the compiler is told to use the fast one through that
equation (`@[csimp]`), so what the conformance driver runs is the model the theorems are about. No
other definition of the model has a compiled replacement (`implemented_by`, `extern`) or is
`unsafe`.

## Left out

* Precipitation does nothing: the biome of the harness world, `the_void`, has none and never
  freezes. Only the draws are made.
* The random tick of a fluid is that of its block: the only fluid that gets one is lava
  (`LavaFluid.randomTick`, lava setting fire to what is around it), the only block that holds
  lava is the lava block, and `LiquidBlock.randomTick` is the random tick of its fluid
  (`Redstone.Component.LavaFire`). So a lava block gets it twice, as in the game.
* Thunder and mob spawning, which the game does in the same pass, need a player nearby
  (`collectSpawningChunks`); there is none.
-/

@[expose] public section

namespace Redstone

namespace RandomTick

/-! ### The table of ticking chunks -/

/-- `ChunkPos.pack(x, z)`. -/
def packChunk (x z : Int) : UInt64 :=
  let lo : UInt64 := (x % 2 ^ 32).toNat.toUInt64
  let hi : UInt64 := (z % 2 ^ 32).toNat.toUInt64
  lo ||| (hi <<< 32)

/-- The low 32 bits of `v` as a Java `int`. -/
def toInt32 (v : UInt64) : Int :=
  let n := (v &&& 0xFFFFFFFF).toNat
  if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

/-- `ChunkPos.unpack(key)`: the x and the z of the chunk. -/
def unpackChunk (key : UInt64) : Int × Int := (toInt32 key, toInt32 (key >>> 32))

/-- `HashCommon.mix(long)` of fastutil. -/
def mix (x : UInt64) : UInt64 :=
  let h := x * 0x9E3779B97F4A7C15
  let h := h ^^^ (h >>> 32)
  h ^^^ (h >>> 16)

/-- A `Long2ByteOpenHashMap` with load factor 0.75: open addressing with linear probing in a
table of `n` slots, `n` a power of two. The key 0 marks a free slot; the entry of the key 0 is
kept apart (`containsNullKey`, the slot `n` of the game's arrays). -/
structure ChunkTable where
  n : Nat := 16
  key : Array UInt64 := Array.replicate 16 0
  value : Array Nat := Array.replicate 16 0
  /-- The number of entries with a key other than 0. -/
  realSize : Nat := 0
  /-- The value of the key 0, when it is in the map. -/
  nullValue : Option Nat := none

namespace ChunkTable

/-- `size`. -/
def size (t : ChunkTable) : Nat := t.realSize + (if t.nullValue.isSome then 1 else 0)

/-- `HashCommon.maxFill(n, 0.75)`. -/
def maxFill (n : Nat) : Nat := min ((3 * n + 3) / 4) (n - 1)

/-- The slot of `k`, or the free slot where it would go: linear probing from `pos`. -/
def probe (t : ChunkTable) (k : UInt64) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos =>
    let cur : UInt64 := t.key[pos]!
    if cur = 0 ∨ cur = k then pos else probe t k fuel ((pos + 1) % t.n)

/-- The home slot of `k` in a table of `n` slots. -/
def home (n : Nat) (k : UInt64) : Nat := (mix k).toNat % n

/-- `rehash(newN)`: the entries are moved into a table of `newN` slots, in the order of the old
table from its last slot down. -/
def rehash (t : ChunkTable) (newN : Nat) : ChunkTable :=
  let empty : ChunkTable :=
    { n := newN, key := Array.replicate newN 0, value := Array.replicate newN 0
      realSize := t.realSize, nullValue := t.nullValue }
  (List.range t.n).reverse.foldl (init := empty) fun acc i =>
    let k : UInt64 := t.key[i]!
    if k = 0 then acc
    else
      let pos := acc.probe k newN (home newN k)
      { acc with key := acc.key.set! pos k, value := acc.value.set! pos t.value[i]! }

/-- The least `k` with `n ≤ 2 ^ k`: `Nat.clog 2 n` of Mathlib. -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-- `HashCommon.arraySize(expected, 0.75)`: the least power of two that is at least
`expected / 0.75`, and at least 2. -/
def arraySize (expected : Nat) : Nat := max 2 (2 ^ clog2 ((4 * expected + 2) / 3))

/-- The end of `insert`: `if (size++ >= maxFill) rehash(arraySize(size + 1, f))`, for a table
whose size has been increased already. -/
def grow (t : ChunkTable) : ChunkTable :=
  if t.size - 1 ≥ maxFill t.n then t.rehash (arraySize (t.size + 1)) else t

/-- `put(k, v)`. -/
def put (t : ChunkTable) (k : UInt64) (v : Nat) : ChunkTable :=
  if k = 0 then
    if t.nullValue.isSome then { t with nullValue := some v }
    else grow { t with nullValue := some v }
  else
    let pos := t.probe k t.n (home t.n k)
    if t.key[pos]! = k then { t with value := t.value.set! pos v }
    else
      grow { t with
        key := t.key.set! pos k, value := t.value.set! pos v, realSize := t.realSize + 1 }

/-- `containsKey(k)`. -/
def contains (t : ChunkTable) (k : UInt64) : Bool :=
  if k = 0 then t.nullValue.isSome else t.key[t.probe k t.n (home t.n k)]! = k

/-- The entries in the order of `Long2ByteMaps.fastIterable`: the key 0 first, then the table
from its last slot down. -/
def entries (t : ChunkTable) : List (UInt64 × Nat) :=
  (t.nullValue.map fun v => ((0 : UInt64), v)).toList ++
    (List.range t.n).reverse.filterMap fun i =>
      let k : UInt64 := t.key[i]!
      if k = 0 then none else some (k, t.value[i]!)

end ChunkTable

/-- `ChunkMap.FORCED_TICKET_LEVEL`, the level of a force-loaded chunk: entity ticking. -/
def forcedTicketLevel : Nat := 31

/-- `ServerLevel.setChunkForced(x, z, true)` as the simulation chunk tracker sees it: the chunk
gets the level of the ticket, and each of its eight neighbours that has none gets the next
level (`ChunkTracker.checkNeighborsAfterUpdate`, x outside, z inside). -/
def forceChunk (t : ChunkTable) (x z : Int) : ChunkTable :=
  let offsets : List Int := [-1, 0, 1]
  offsets.foldl (init := t.put (packChunk x z) forcedTicketLevel) fun t dx =>
    offsets.foldl (init := t) fun t dz =>
      let k := packChunk (x + dx) (z + dz)
      if (dx = 0 ∧ dz = 0) ∨ t.contains k then t else t.put k (forcedTicketLevel + 1)

/-- The chunk coordinates the harness force-loads, in each direction (`Recorder.REGION_MIN_CHUNK`
to `REGION_MAX_CHUNK`). -/
def harnessChunkRange : List Int := (List.range 24).map fun (i : Nat) => (i : Int) - 8

/-- `simulationChunkTracker.chunks` of the harness world. -/
def harnessTable : ChunkTable :=
  harnessChunkRange.foldl (init := {}) fun t x => harnessChunkRange.foldl (init := t) fun t z =>
    forceChunk t x z

/-- The chunks that tick, in the order in which `ChunkMap.forEachBlockTickingChunk` goes through
them: the entries of the table whose level makes them entity ticking
(`ChunkLevel.isEntityTicking`). -/
def tickingChunks : Array (Int × Int) :=
  (harnessTable.entries.filterMap fun (k, level) =>
    if level ≤ forcedTicketLevel then some (unpackChunk k) else none).toArray

-- The two ends of the order, as read from the table of a running server.
#guard tickingChunks.size = 576
#guard tickingChunks.toList.take 7 =
  [(0, 0), (-1, 14), (11, 13), (10, -1), (13, 8), (11, -7), (9, 4)]
#guard tickingChunks.toList.drop 573 = [(-7, 13), (9, 2), (-6, 12)]

/-! ### One chunk -/

/-- The step of `Level.randValue` in `getBlockRandomPos`. -/
def nextRandValue (randValue : Nat) : Nat := (randValue * 3 + 1013904223) % 2 ^ 32

/-- `Level.getBlockRandomPos(xo, yo, zo, 15)`: a position in the 16 × 16 × 16 cube at
`(xo, yo, zo)`, drawn from `Level.randValue`. -/
def getBlockRandomPos (xo yo zo : Int) : M Pos :=
  modifyGet fun l =>
    let r := nextRandValue l.randValue
    -- `val = randValue >> 2`, then `val & 15`, `val >> 16 & 15` and `val >> 8 & 15`.
    (⟨xo + ((r >>> 2) % 16 : Nat), yo + ((r >>> 18) % 16 : Nat), zo + ((r >>> 10) % 16 : Nat)⟩,
      { l with randValue := r })

/-- One draw of `nextInt(48)` from the level's generator: the generator afterwards, and whether
the draw gave zero. -/
def drawRef (random : JavaRandom) : JavaRandom × Bool :=
  ((random.nextInt 48).2, (random.nextInt 48).1 == 0)

/-- One draw for the precipitation with the draw `draw`, and a step `next` of `randValue`
(`getBlockRandomPos`) when it gave zero. -/
def stepRefWith (draw : JavaRandom → JavaRandom × Bool) (next : Nat → Nat) (s : JavaRandom × Nat) :
    JavaRandom × Nat :=
  ((draw s.1).1, if (draw s.1).2 then next s.2 else s.2)

/-- The `iceandsnow` part of `ServerLevel.tickChunk` for one chunk: `speed` draws of
`nextInt(48)`, and for every zero a `getBlockRandomPos`, whose position goes to
`tickPrecipitation`, which does nothing in the world of the harness. Only the two generators
change, so this is a function on them: the level's random number generator and `randValue`.

The loop is `iterate` of a step that takes the draw as an argument: the proofs below work
with any draw, so the kernel never meets the rejection loop of `nextInt`, with its 128 steps of
fuel, on a seed it cannot compute (with the draw inline it tried to, and gave up). -/
def iceAndSnowRef (speed : Nat) (s : JavaRandom × Nat) : JavaRandom × Nat :=
  iterate (stepRefWith drawRef nextRandValue) speed s

/-- The step of the generator, `seed * 0x5DEECE66D + 0xB` modulo `2 ^ 48`, in 64-bit
arithmetic. -/
def nextSeed64 (seed : UInt64) : UInt64 := (seed * 0x5DEECE66D + 0xB) &&& 0xFFFFFFFFFFFF

/-- The rejection loop of `nextInt(48)` on the 48-bit seed in 64-bit arithmetic, as Java has
it: the seed after the draw that was accepted. When the fuel runs out (`JavaRandom.nextIntLoop`
then answers 0) the top bit is set. -/
def nextInt48Seed : Nat → UInt64 → UInt64
  | 0, seed => seed ||| 0x8000000000000000
  | fuel + 1, seed =>
    let seed := nextSeed64 seed
    let bits := seed >>> 17
    if bits - bits % (48 : UInt64) + 47 < 0x80000000 then seed else nextInt48Seed fuel seed

/-- One draw of `nextInt(48)` from the seed `seed` in 64-bit arithmetic: the seed afterwards,
and whether the draw gave zero (or the fuel ran out, when `JavaRandom.nextIntLoop` answers 0). -/
def drawFast (seed : UInt64) : UInt64 × Bool :=
  let drawn := nextInt48Seed 128 seed
  let seed := drawn &&& 0xFFFFFFFFFFFF
  (seed, drawn ≥ 0x8000000000000000 || (seed >>> 17) % (48 : UInt64) == 0)

/-- One draw on words with the draw `draw`, and the count of zeros. -/
def stepFastWith (draw : UInt64 → UInt64 × Bool) (s : UInt64 × Nat) : UInt64 × Nat :=
  let d := draw s.1
  (d.1, if d.2 then s.2 + 1 else s.2)

/-- `n` steps of `stepFastWith draw` from the seed `seed` and the count `zeros`, as a loop that
the compiler specializes to the draw. -/
@[specialize]
def loopFastWith (draw : UInt64 → UInt64 × Bool) : Nat → UInt64 → Nat → UInt64 × Nat
  | 0, seed, zeros => (seed, zeros)
  | n + 1, seed, zeros =>
    let d := draw seed
    loopFastWith draw n d.1 (if d.2 then zeros + 1 else zeros)

/-- `iceAndSnowRef` computed with machine words. The arithmetic of the generator is modulo
`2 ^ 48`, so the 64-bit product gives the same seed (`iceAndSnow_eq_fast`). -/
def iceAndSnowFast (speed : Nat) (s : JavaRandom × Nat) : JavaRandom × Nat :=
  if speed = 0 then s
  else
    let r := loopFastWith drawFast speed s.1.seed.toUInt64 0
    (⟨r.1.toNat⟩, iterate nextRandValue r.2 s.2)

/-- `iceAndSnowRef`. A game tick makes `random_tick_speed` draws for each of the 576 chunks,
and with numbers of arbitrary size that is what a scenario with a high speed spends its time
on, so compiled code runs `iceAndSnowFast` in its place: `iceAndSnow_eq_fast` below, a
`csimp` lemma, proves the two equal for every speed and every state, so the model that
the conformance driver runs is the one the theorems are about. -/
def iceAndSnow (speed : Nat) (s : JavaRandom × Nat) : JavaRandom × Nat := iceAndSnowRef speed s

/-! #### The fast path is the reference

A word `u` stands for the seed `n` of a `JavaRandom` when the two agree in their low 48 bits
(`SeedRel`): the step of the generator only looks at those bits, and a 64-bit product keeps
them. -/

/-- The word `u` and the number `n` agree modulo `2 ^ 48`. -/
def SeedRel (u : UInt64) (n : Nat) : Prop := u.toNat % 2 ^ 48 = n % 2 ^ 48

private theorem ite_of_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_of_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem toNat_mask (x : UInt64) : (x &&& 0xFFFFFFFFFFFF).toNat = x.toNat % 2 ^ 48 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFFFFFF : UInt64).toNat = 2 ^ 48 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem nextSeed64_toNat (u : UInt64) (n : Nat) (h : SeedRel u n) :
    (nextSeed64 u).toNat = (n * 0x5DEECE66D + 0xB) &&& JavaRandom.mask := by
  rw [nextSeed64, toNat_mask, JavaRandom.mask, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_add,
    UInt64.toNat_mul, show (0x5DEECE66D : UInt64).toNat = 0x5DEECE66D from rfl,
    show (0xB : UInt64).toNat = 0xB from rfl]
  unfold SeedRel at h
  omega

private theorem nextSeed64_lt (u : UInt64) : (nextSeed64 u).toNat < 2 ^ 48 := by
  rw [nextSeed64, toNat_mask]
  exact Nat.mod_lt _ (by decide)

private theorem mask_of_lt (s : UInt64) (hs : s.toNat < 2 ^ 48) : s &&& 0xFFFFFFFFFFFF = s := by
  rw [← UInt64.toNat_inj, toNat_mask, Nat.mod_eq_of_lt hs]

private theorem mask_or_top (s : UInt64) (hs : s.toNat < 2 ^ 48) :
    (s ||| 0x8000000000000000) &&& 0xFFFFFFFFFFFF = s := by
  rw [← UInt64.toNat_inj, toNat_mask, UInt64.toNat_or, Nat.or_mod_two_pow,
    show (0x8000000000000000 : UInt64).toNat % 2 ^ 48 = 0 from rfl, Nat.or_zero,
    Nat.mod_eq_of_lt hs]

private theorem top_le_or (s : UInt64) : s ||| 0x8000000000000000 ≥ 0x8000000000000000 := by
  rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_or]
  exact Nat.right_le_or

private theorem not_top_le (s : UInt64) (hs : s.toNat < 2 ^ 48) : ¬ s ≥ 0x8000000000000000 := by
  rw [ge_iff_le, UInt64.le_iff_toNat_le,
    show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  omega

/-- The test of the rejection loop, on words and on numbers. -/
private theorem accept_iff (s : UInt64) (hs : s.toNat < 2 ^ 48) :
    (s >>> 17 - (s >>> 17) % (48 : UInt64) + 47 < 0x80000000) ↔
      (s.toNat >>> 17 - (s.toNat >>> 17) % 48 + (48 - 1) < 2 ^ 31) := by
  have hle : (s >>> 17) % (48 : UInt64) ≤ s >>> 17 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hle,
    UInt64.toNat_mod, UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
  omega

private theorem zero_iff (s : UInt64) :
    (((s >>> 17) % (48 : UInt64) == 0) = true) ↔ (s.toNat >>> 17) % 48 = 0 := by
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod]

private theorem nextInt48Seed_succ (f : Nat) (u : UInt64) :
    nextInt48Seed (f + 1) u =
      if nextSeed64 u >>> 17 - (nextSeed64 u >>> 17) % (48 : UInt64) + 47 < 0x80000000 then
        nextSeed64 u
      else nextInt48Seed f (nextSeed64 u) := by
  rw [nextInt48Seed]

private theorem nextIntLoop_succ (f n : Nat) :
    JavaRandom.nextIntLoop 48 (f + 1) ⟨n⟩ =
      if ((n * 0x5DEECE66D + 0xB) &&& JavaRandom.mask) >>> 17 -
          (((n * 0x5DEECE66D + 0xB) &&& JavaRandom.mask) >>> 17) % 48 + (48 - 1) < 2 ^ 31 then
        ((((n * 0x5DEECE66D + 0xB) &&& JavaRandom.mask) >>> 17) % 48,
          ⟨(n * 0x5DEECE66D + 0xB) &&& JavaRandom.mask⟩)
      else JavaRandom.nextIntLoop 48 f ⟨(n * 0x5DEECE66D + 0xB) &&& JavaRandom.mask⟩ := by
  rw [JavaRandom.nextIntLoop]
  rfl

/-- The rejection loop of `nextInt(48)` on words and on numbers, with fuel `f + 1`: the same
seed afterwards, and a zero for the same draws. -/
theorem nextInt48Seed_spec (f : Nat) (u : UInt64) (n : Nat) (h : SeedRel u n) :
    (JavaRandom.nextIntLoop 48 (f + 1) ⟨n⟩).2 =
        ⟨(nextInt48Seed (f + 1) u &&& 0xFFFFFFFFFFFF).toNat⟩ ∧
      ((JavaRandom.nextIntLoop 48 (f + 1) ⟨n⟩).1 = 0 ↔
        (nextInt48Seed (f + 1) u ≥ 0x8000000000000000 ||
          ((nextInt48Seed (f + 1) u &&& 0xFFFFFFFFFFFF) >>> 17) % (48 : UInt64) == 0) = true) := by
  induction f generalizing u n with
  | zero =>
    rw [nextInt48Seed_succ, nextIntLoop_succ, ← nextSeed64_toNat u n h]
    have hlt := nextSeed64_lt u
    generalize nextSeed64 u = s at hlt ⊢
    by_cases hc : s >>> 17 - (s >>> 17) % (48 : UInt64) + 47 < 0x80000000
    · rw [ite_of_pos hc, ite_of_pos ((accept_iff s hlt).1 hc), mask_of_lt s hlt]
      refine ⟨rfl, ?_⟩
      simp only [not_top_le s hlt, decide_false, Bool.false_or, zero_iff]
    · rw [ite_of_neg hc, ite_of_neg (mt (accept_iff s hlt).2 hc), nextInt48Seed.eq_1,
        JavaRandom.nextIntLoop.eq_1, mask_or_top s hlt]
      refine ⟨rfl, ?_⟩
      simp only [top_le_or, decide_true, Bool.true_or]
  | succ f ih =>
    rw [nextInt48Seed_succ, nextIntLoop_succ, ← nextSeed64_toNat u n h]
    have hlt := nextSeed64_lt u
    generalize nextSeed64 u = s at hlt ⊢
    by_cases hc : s >>> 17 - (s >>> 17) % (48 : UInt64) + 47 < 0x80000000
    · rw [ite_of_pos hc, ite_of_pos ((accept_iff s hlt).1 hc), mask_of_lt s hlt]
      refine ⟨rfl, ?_⟩
      simp only [not_top_le s hlt, decide_false, Bool.false_or, zero_iff]
    · rw [ite_of_neg hc, ite_of_neg (mt (accept_iff s hlt).2 hc)]
      exact ih s s.toNat rfl

/-- One draw of `nextInt(48)`, on numbers and on words: afterwards the two stand for the same
seed, and both say whether the draw gave zero. -/
theorem drawRef_eq (u : UInt64) (n : Nat) (h : SeedRel u n) :
    drawRef ⟨n⟩ = (⟨(drawFast u).1.toNat⟩, (drawFast u).2) := by
  have hspec := nextInt48Seed_spec 127 u n h
  rw [show (127 + 1 : Nat) = 128 from rfl] at hspec
  have hnext : JavaRandom.nextInt ⟨n⟩ 48 = JavaRandom.nextIntLoop 48 128 ⟨n⟩ := by
    rw [JavaRandom.nextInt, ite_of_neg (show ¬ (48 &&& (48 - 1) = 0) by decide)]
  unfold drawRef drawFast
  rw [hnext, Prod.mk.injEq]
  refine ⟨hspec.1, ?_⟩
  rw [Bool.eq_iff_iff, beq_iff_eq]
  exact hspec.2

/-- One step on numbers and on words, from the same seed, for draws that agree. -/
theorem stepWith_eq (dR : JavaRandom → JavaRandom × Bool) (dF : UInt64 → UInt64 × Bool)
    (g : Nat → Nat) (hd : ∀ u n, SeedRel u n → dR ⟨n⟩ = (⟨(dF u).1.toNat⟩, (dF u).2))
    (u : UInt64) (n z v : Nat) (h : SeedRel u n) :
    stepRefWith dR g (⟨n⟩, iterate g z v) =
      (⟨(stepFastWith dF (u, z)).1.toNat⟩, iterate g ((stepFastWith dF (u, z)).2) v) := by
  unfold stepRefWith stepFastWith
  dsimp only
  rw [hd u n h]
  generalize dF u = q
  obtain ⟨u', b⟩ := q
  cases b
  · rfl
  · change (_, g (iterate g z v)) = (_, iterate g (z + 1) v)
    rw [iterate_succ_apply']

/-- `speed` steps on numbers and on words, from the same seed, for draws that agree. -/
theorem iterate_stepWith_eq (dR : JavaRandom → JavaRandom × Bool) (dF : UInt64 → UInt64 × Bool)
    (g : Nat → Nat) (hd : ∀ u n, SeedRel u n → dR ⟨n⟩ = (⟨(dF u).1.toNat⟩, (dF u).2))
    (speed : Nat) (u : UInt64) (z v : Nat) :
    iterate (stepRefWith dR g) speed (⟨u.toNat⟩, iterate g z v) =
      (⟨(iterate (stepFastWith dF) speed (u, z)).1.toNat⟩,
        iterate g ((iterate (stepFastWith dF) speed (u, z)).2) v) := by
  induction speed generalizing u z with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply,
      stepWith_eq dR dF g hd u u.toNat z v rfl]
    generalize stepFastWith dF (u, z) = q
    obtain ⟨u', z'⟩ := q
    exact ih u' z'

/-- At least one step from any state, on numbers and on words, for draws that agree: the word
starts from the 64 low bits of the seed and no zeros. -/
theorem iterate_stepWith_eq_start (dR : JavaRandom → JavaRandom × Bool)
    (dF : UInt64 → UInt64 × Bool) (g : Nat → Nat)
    (hd : ∀ u n, SeedRel u n → dR ⟨n⟩ = (⟨(dF u).1.toNat⟩, (dF u).2)) (k n v : Nat) :
    iterate (stepRefWith dR g) (k + 1) (⟨n⟩, v) =
      (⟨(iterate (stepFastWith dF) (k + 1) (n.toUInt64, 0)).1.toNat⟩,
        iterate g ((iterate (stepFastWith dF) (k + 1) (n.toUInt64, 0)).2) v) := by
  have h : SeedRel n.toUInt64 n := by
    unfold SeedRel
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide)]
  have h1 : stepRefWith dR g (⟨n⟩, v) = _ := stepWith_eq dR dF g hd n.toUInt64 n 0 v h
  rw [iterate_succ_apply, iterate_succ_apply, h1]
  generalize stepFastWith dF (n.toUInt64, 0) = q
  obtain ⟨u', z'⟩ := q
  exact iterate_stepWith_eq dR dF g hd k u' z' v

/-- The loop is the iteration of the step. -/
theorem loopFastWith_eq (draw : UInt64 → UInt64 × Bool) (n : Nat) (seed : UInt64) (zeros : Nat) :
    loopFastWith draw n seed zeros = iterate (stepFastWith draw) n (seed, zeros) := by
  induction n generalizing seed zeros with
  | zero => rfl
  | succ k ih =>
    rw [loopFastWith, iterate_succ_apply, ih]
    rfl

/-- The fast path of the random ticks is their definition, for every speed and every state of
the generators. Compiled code uses `iceAndSnowFast` through this lemma. -/
@[csimp]
theorem iceAndSnow_eq_fast : @iceAndSnow = @iceAndSnowFast := by
  funext speed s
  obtain ⟨⟨n⟩, v⟩ := s
  unfold iceAndSnow iceAndSnowFast iceAndSnowRef
  cases speed with
  | zero => rfl
  | succ k =>
    rw [ite_of_neg (show k + 1 ≠ 0 by omega), loopFastWith_eq]
    exact iterate_stepWith_eq_start drawRef drawFast nextRandValue drawRef_eq k n v

/-- `FluidState.isRandomlyTicking`: lava. -/
def fluidIsRandomlyTicking (s : FluidState) : Bool := s.fluid.isLava

/-- `LevelChunkSection.isRandomlyTicking` for the section with the corner `(minX, minY, minZ)`:
it holds a block that gets random ticks. Only the part of the section inside `box` is looked
at. -/
def sectionIsRandomlyTicking (l : Level) (box : Pos × Pos) (minX minY minZ : Int) : Bool :=
  let range (lo hi : Int) : List Int := (List.range (hi + 1 - lo).toNat).map fun (i : Nat) => lo + i
  (range (max minX box.1.x) (min (minX + 15) box.2.x)).any fun x =>
    (range (max minY box.1.y) (min (minY + 15) box.2.y)).any fun y =>
      (range (max minZ box.1.z) (min (minZ + 15) box.2.z)).any fun z =>
        let b := l.blockAt ⟨x, y, z⟩
        b.attrs.randomlyTicks || fluidIsRandomlyTicking b.fluidState

/-- The random tick of the block `state` at `p` (`BlockState.randomTick`): copper weathers
(the `randomTick` of every copper class is `Component.Weathering.randomTick`), and any other
block does what its behaviour says. -/
def randomTickBlock (state : Block) (p : Pos) : M Unit := do
  if (Block.Weathering.age? state.id).isSome then Component.Weathering.randomTick state p
  else (← Level.behaviour state).randomTick p

/-- The random tick of the fluid of the block `state` at `p` (`FluidState.randomTick`). The
fluid is lava, so the block is a lava block, whose own random tick does nothing but pass the
tick on to its fluid (`LiquidBlock.randomTick`): the random tick of the fluid is the random tick
of the behaviour of the block. -/
def randomTickFluid (state : Block) (p : Pos) : M Unit := do
  (← Level.behaviour state).randomTick p

/-- `p` lies in the box. -/
def inBox (box : Pos × Pos) (p : Pos) : Bool :=
  box.1.x ≤ p.x && p.x ≤ box.2.x && box.1.y ≤ p.y && p.y ≤ box.2.y &&
    box.1.z ≤ p.z && p.z ≤ box.2.z

/-- One random tick in the section with the corner `(minX, minY, minZ)`: the body of the inner
loop of `ServerLevel.tickChunk`. A block outside `box` that would get a random tick is one
the level did not announce (`Level.randomTickBox`): `Level.overflow`. -/
def randomTickIn (box : Pos × Pos) (minX minY minZ : Int) : M Unit := do
  let p ← getBlockRandomPos minX minY minZ
  let state ← Level.getBlock p
  let fluidState := state.fluidState
  if !inBox box p then
    if state.attrs.randomlyTicks || fluidIsRandomlyTicking fluidState then Level.setOverflow
  else
    if state.attrs.randomlyTicks then randomTickBlock state p
    if fluidIsRandomlyTicking fluidState then randomTickFluid state p

/-- The section indices of a chunk of the overworld, from the bottom: section `i` begins at
y = `16 * i - 64`. -/
def sectionCount : Nat := 24

/-- The chunk meets the box. -/
def chunkMeetsBox (box : Pos × Pos) (chunk : Int × Int) : Bool :=
  box.1.x ≤ chunk.1 * 16 + 15 && chunk.1 * 16 ≤ box.2.x &&
    box.1.z ≤ chunk.2 * 16 + 15 && chunk.2 * 16 ≤ box.2.z

/-- How many chunks meet the box. -/
def boxChunkCount (box : Pos × Pos) : Nat :=
  ((box.2.x / 16 + 1 - box.1.x / 16).toNat) * ((box.2.z / 16 + 1 - box.1.z / 16).toNat)

/-- `ServerLevel.tickChunk(chunk, speed)` for the chunk `(cx, cz)`. -/
def tickChunk (box : Option (Pos × Pos)) (speed : Nat) (chunk : Int × Int) : M Unit := do
  let minX := chunk.1 * 16
  let minZ := chunk.2 * 16
  modify fun l =>
    let (random, randValue) := iceAndSnow speed (l.random, l.randValue)
    { l with random, randValue }
  if let some box := box then
    if chunkMeetsBox box chunk then
      (List.range sectionCount).forM fun i => do
        let minY := 16 * (i : Int) - 64
        if sectionIsRandomlyTicking (← get) box minX minY minZ then
          (List.range speed).forM fun _ => randomTickIn box minX minY minZ

end RandomTick

namespace Level

/-- The random ticks of one game tick, for a positive `random_tick_speed`: every ticking chunk
in turn (`ChunkMap.forEachBlockTickingChunk`). A box that reaches beyond the ticking chunks
holds blocks whose random ticks the model cannot place in the order: `Level.overflow`. -/
def randomTicks : M Unit := do
  let l ← get
  if let some box := l.randomTickBox then
    if (RandomTick.tickingChunks.filter (RandomTick.chunkMeetsBox box)).size
        ≠ RandomTick.boxChunkCount box then
      setOverflow
  RandomTick.tickingChunks.forM (RandomTick.tickChunk l.randomTickBox l.randomTickSpeed)

/-- `ServerChunkCache.tickChunks`: the random ticks of one game tick. With the game rule
`random_tick_speed` at zero nothing is drawn and nothing happens. -/
def tickChunks : M Unit := do
  if (← get).randomTickSpeed = 0 then pure () else randomTicks

/-- With `random_tick_speed` at zero the random-tick phase leaves the level as it is. -/
theorem tickChunks_of_speed_zero (env : Env) (l : Level) (h : l.randomTickSpeed = 0) :
    (tickChunks.run env).run l = ((), l) := by
  change (if l.randomTickSpeed = 0 then (pure () : M Unit) else randomTicks) env l = ((), l)
  rw [h]
  rfl

end Level

end Redstone
