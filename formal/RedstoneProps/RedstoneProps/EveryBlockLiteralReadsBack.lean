import RedstoneProps.QuiescentLevelStaysForever.Build
import RedstoneProps.QuiescentLevelStaysForever.Tactic

/-!
# Every block can be written out and read back

`checkpoints`, `lit%` and `blk%` write a value as the term that `Repr` prints for it and let
Lean read that term (`Redstone.Proof.parseRepr`). That fails for a value `Repr` prints in a
form that is not a term. It did for every block with the property `open` (doors, trapdoors,
fence gates, barrels): the property is a field named `«open»`, a keyword of Lean, which the
derived `Repr` prints bare.

This file is the regression test. `check_literals`
(`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever/Tactic.lean`) prints each value of a
list, reads it back and compares. It is run on

* the default state of **every block** (`BlockId.all`), which has every property of every
  family of block states as a field;
* the block entity the rules give each of those blocks, which has every field of every kind
  of block entity;
* a level with the blocks that used to fail, open and closed.

The values of the properties are not all covered: a value is a constructor of an enumeration,
a Boolean or a number in a range, and those are printed in the same way whatever the block.
-/

namespace Redstone.Proof.Literals

-- `quoteKeywordFields` puts a field name in `«»`, and leaves alone a name inside a string, a
-- qualified name, and a name that is no field.
#guard quoteKeywordFields (· == "open")
    "{ open := true, s := \"{ open := 1 }\", c := '\"', x := Foo.open, open }" ==
  "{ «open» := true, s := \"{ open := 1 }\", c := '\"', x := Foo.open, open }"

-- Character literals with an escape, short and long, do not hide what follows them.
#guard quoteKeywordFields (· == "open")
    "{ a := '\\'', b := '\\x01', c := '\\u{3b1}', s := \"open := 1\", open := 2 }" ==
  "{ a := '\\'', b := '\\x01', c := '\\u{3b1}', s := \"open := 1\", «open» := 2 }"

check_literals Block : BlockId.all.map Block.default

check_literals BlockEntity :
  BlockId.all.filterMap fun i => (rules.block (Block.default i)).newBlockEntity

/-- The blocks with the property `open`, as the game names them. -/
def openables : List Block :=
  [blk% "minecraft:oak_door[facing=north,half=lower,hinge=left,open=true,powered=false]",
    blk% "minecraft:iron_door[facing=east,half=upper,hinge=right,open=false,powered=true]",
    blk% "minecraft:oak_trapdoor[facing=north,half=bottom,open=true,powered=false,\
      waterlogged=false]",
    blk% "minecraft:oak_fence_gate[facing=north,in_wall=false,open=true,powered=false]",
    blk% "minecraft:barrel[facing=up,open=true]"]

check_literals Block : openables

check_literals Level :
  [Level.ofCells (openables.zipIdx.map fun (b, i) => (⟨i, 0, 0⟩, b))]

end Redstone.Proof.Literals
