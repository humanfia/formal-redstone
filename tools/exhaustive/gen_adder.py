#!/usr/bin/env python3
"""Writes the generated files of Redstone/Props/Exhaustive/FourBitAdder:

    python3 tools/exhaustive/gen_adder.py

* Row<a>C<c>.lean (32 files): `adder_row a c`, the sixteen runs from the circuit at rest with
  that `a` and that carry in.
* Flip/A<a>B<b>C<c>.lean (512 files): `flip_row a b c`, the nine runs in which one lever is
  used on the canonical level of that input. One input per file: the memory of a file grows
  with the number of its checkpoints, and nine runs stay under 6 GB.
* Flip/A<a>.lean (16 files): the 288 runs of one `a`, joined.

The files hold no proof text of their own: the commands of Case.lean write the runs and their
theorems when a file is elaborated. Table.lean and Flips.lean, which join everything, are
written by hand.
"""
import pathlib

root = pathlib.Path(__file__).resolve().parents[2] / "Redstone" / "Props" / "Exhaustive" / "FourBitAdder"
(root / "Flip").mkdir(exist_ok=True)
NS = "Redstone.Exhaustive.FourBitAdder"


def write(name, doc, body, imports=("Redstone.Props.Exhaustive.FourBitAdder.Case",)):
    text = "".join(f"import {i}\n" for i in imports)
    text += f"\n/-! {doc} -/\n\nset_option Elab.async false\n\nnamespace {NS}\n\n{body}\n\nend {NS}\n"
    (root / f"{name}.lean").write_text(text)


def wrap(items, indent="    ", width=100):
    lines, line = [], indent
    for k, item in enumerate(items):
        piece = item + ("," if k + 1 < len(items) else "]")
        if len(line) + len(piece) + 1 > width and line.strip():
            lines.append(line.rstrip())
            line = indent
        line += piece + " "
    lines.append(line.rstrip())
    return "\n".join(lines)


for a in range(16):
    for c in range(2):
        write(f"Row{a:02d}C{c}",
              f"The 4-bit adder from rest: the sixteen inputs with `a = {a}` and carry in `{c}`"
              f" (`row_{a}_{c}`).",
              f"adder_row {a} {c}")
    for b in range(16):
        for c in range(2):
            write(f"Flip/A{a:02d}B{b:02d}C{c}",
                  f"One lever used on the 4-bit adder at rest with the input `{a} + {b}` and carry"
                  f" in `{c}`: the nine\nlevers (`flips_{a}_{b}_{c}`).",
                  f"flip_row {a} {b} {c}")
    names = [f"flips_{a}_{b}_{c} i hi n" for b in range(16) for c in range(2)]
    write(f"Flip/A{a:02d}",
          f"One lever used on the 4-bit adder at rest: the 288 runs with `a = {a}`, joined.",
          f"theorem flipsA_{a} (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :\n"
          f"    Flips {a} b c i n := by\n  interval_cases b <;> cases c\n  exacts [\n"
          + wrap(names) + f"\n\nassert_standard_axioms flipsA_{a}",
          imports=[f"Redstone.Props.Exhaustive.FourBitAdder.Flip.A{a:02d}B{b:02d}C{c}"
                   for b in range(16) for c in range(2)])
