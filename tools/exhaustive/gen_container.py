#!/usr/bin/env python3
"""Writes the generated files of Redstone/Props/Exhaustive/ItemSorter, Redstone/Props/Exhaustive/DropperTFF and
Redstone/Props/Exhaustive/HopperClock:

    python3 tools/exhaustive/gen_container.py [sorter|tff|clock|all]

* ItemSorter/Rounds/R<a>.lean: the rounds `n` with `a <= n < a + SORTER_STEP` (`Round n`, one
  `checkpoints` run of 16 game ticks each), joined into `rounds_<a>`.
* ItemSorter/AllRounds.lean: every round from 1 to `capacity`, joined.
* DropperTFF/Pulses/P<a>.lean: the pulses `j` with `a <= j < a + TFF_STEP` (`Pulse j`), joined
  into `pulses_<a>`.
* DropperTFF/AllPulses.lean: every pulse below `TFF_PULSES`, joined.
* HopperClock/Periods<k>/P<a>.lean: the periods of Etho's hopper clock with k items
  (`Period clock<k> j`, one `checkpoints` run of one period each, what `observe` sees in each
  of its game ticks and that none of them sets `overflow`), joined in HopperClock/AllPeriods<k>.lean; HopperClock/Runs.lean
  (written by hand) states the result.

The shards of .github/workflows/exhaustive.yml name every file of Rounds/, Pulses/ and
Periods<k>/: change them with the ranges here. The files hold no evaluation of their own beyond what the commands `checkpoints` and
`circuit_decide` do when a file is elaborated. Basic.lean of each directory, ItemSorter/First.lean,
ItemSorter/Sorts.lean, DropperTFF/Toggles.lean and HopperClock/Runs.lean are written by hand.
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2] / "Redstone" / "Props" / "Exhaustive"

# The chest of the sorting cell takes 27 * 64 = 1728 items; the round from `canon 1728` ends
# with the chest full (`canon 1729`). Rounds 1 .. 1728.
SORTER_LAST = 1728
SORTER_STEP = 16

TFF_PULSES = 2048
TFF_STEP = 24

# Etho's hopper clock: (items, period, periods checked, periods per file).
CLOCKS = [(1, 14, 720, 30), (2, 20, 500, 20), (3, 36, 280, 12)]


def wrap(items, indent="    ", width=100, close="]"):
    lines, line = [], indent
    for k, item in enumerate(items):
        piece = item + ("," if k + 1 < len(items) else close)
        if len(line) + len(piece) + 1 > width and line.strip():
            lines.append(line.rstrip())
            line = indent
        line += piece + " "
    lines.append(line.rstrip())
    return "\n".join(lines)


def write(path, imports, doc, ns, opens, body):
    text = "".join(f"import {i}\n" for i in imports)
    text += f"\n/-! {doc} -/\n\nset_option Elab.async false\n\nnamespace {ns}\n\n"
    text += "".join(f"open {o}\n" for o in opens)
    text += f"\n{body}\n\nend {ns}\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def ranges(first, last, step):
    """[a, b) ranges covering first .. last (inclusive)."""
    out, a = [], first
    while a <= last:
        b = min(a + step, last + 1)
        out.append((a, b))
        a = b
    return out


def join_cases(var, rs, name_of, hyp_lo):
    """A proof of `P var` from `lo <= var`, `var < hi` by splitting at the bounds of `rs`."""
    lines = []
    for k, (a, b) in enumerate(rs):
        if k + 1 < len(rs):
            lines.append(f"  rcases Nat.lt_or_ge {var} {b} with h | h")
            lines.append(f"  · exact {name_of(a)} {var} {hyp_lo if k == 0 else 'hlo'} h")
            lines.append(f"  have hlo : {b} ≤ {var} := h")
        else:
            lines.append(f"  exact {name_of(a)} {var} {hyp_lo if k == 0 else 'hlo'} hhi")
    return "\n".join(lines)


def clear(directory):
    """Removes the files an earlier run wrote, so that a change of the ranges leaves none
    behind."""
    for f in directory.glob("*.lean"):
        f.unlink()


def sorter():
    clear(ROOT / "ItemSorter" / "Rounds")
    ns = "Redstone.Exhaustive.ItemSorter"
    opens = ["Redstone.Theorems.ContainerSignal.ItemSorter"]
    rs = ranges(1, SORTER_LAST, SORTER_STEP)
    for a, b in rs:
        body = []
        for n in range(a, b):
            body.append(f"/-- The sorter after {n} item{'s' if n > 1 else ''}, with the next item in the line. -/\n"
                        f"def start_{n} : Level := feedIn (canon {n})\n\n"
                        f"checkpoints round{n} := roundSchedule from start_{n}\n\n"
                        f"theorem round_{n} : Round {n} :=\n"
                        f"  round_of_run rfl round{n}_run (by circuit_decide) (by circuit_decide)\n")
        names = [f"round_{n}" for n in range(a, b)]
        body.append(f"theorem rounds_{a} (n : ℕ) (h1 : {a} ≤ n) (h2 : n < {b}) : Round n := by\n"
                    f"  interval_cases n\n  exacts [\n" + wrap(names) +
                    f"\n\nassert_standard_axioms rounds_{a}")
        write(ROOT / "ItemSorter" / "Rounds" / f"R{a:04d}.lean",
              ["Redstone.Props.Exhaustive.ItemSorter.Basic"],
              f"The item sorter: the rounds from `canon n` for `{a} ≤ n < {b}` (`rounds_{a}`).",
              ns, opens, "\n".join(body))
    imports = ["Redstone.Props.Exhaustive.ItemSorter.First"] + \
        [f"Redstone.Props.Exhaustive.ItemSorter.Rounds.R{a:04d}" for a, _ in rs]
    proof = join_cases("n", rs, lambda a: f"rounds_{a}", "h1")
    body = (f"/-- Every round from `canon n`, `1 ≤ n ≤ {SORTER_LAST}`. -/\n"
            f"theorem all_rounds (n : ℕ) (h1 : 1 ≤ n) (hhi : n < {SORTER_LAST + 1}) : Round n := by\n"
            f"{proof}\n\nassert_standard_axioms all_rounds")
    write(ROOT / "ItemSorter" / "AllRounds.lean", imports,
          f"The item sorter: every round from `canon n` for `1 ≤ n ≤ {SORTER_LAST}`, joined.",
          ns, opens, body)


def tff():
    clear(ROOT / "DropperTFF" / "Pulses")
    ns = "Redstone.Exhaustive.DropperTFF"
    opens = ["Redstone.Theorems.ContainerSignal.DropperTFF"]
    rs = ranges(0, TFF_PULSES - 1, TFF_STEP)
    for a, b in rs:
        body = []
        for j in range(a, b):
            body.append(f"/-- The circuit after {j} pulse{'' if j == 1 else 's'}. -/\n"
                        f"def start_{j} : Level := canon {j}\n\n"
                        f"checkpoints pulse{j} := schedule from start_{j}\n\n"
                        f"theorem pulse_{j} : Pulse {j} :=\n"
                        f"  pulse_of_run pulse{j}_run (by circuit_decide) (by circuit_decide)\n")
        names = [f"pulse_{j}" for j in range(a, b)]
        body.append(f"theorem pulses_{a} (j : ℕ) (h1 : {a} ≤ j) (h2 : j < {b}) : Pulse j := by\n"
                    f"  interval_cases j\n  exacts [\n" + wrap(names) +
                    f"\n\nassert_standard_axioms pulses_{a}")
        write(ROOT / "DropperTFF" / "Pulses" / f"P{a:04d}.lean",
              ["Redstone.Props.Exhaustive.DropperTFF.Basic"],
              f"The dropper T flip-flop: the pulses from `canon j` for `{a} ≤ j < {b}`"
              f" (`pulses_{a}`).", ns, opens, "\n".join(body))
    imports = [f"Redstone.Props.Exhaustive.DropperTFF.Pulses.P{a:04d}" for a, _ in rs]
    proof = join_cases("j", rs, lambda a: f"pulses_{a}", "(Nat.zero_le j)")
    body = (f"/-- The number of pulses that are checked. -/\n"
            f"def checkedPulses : ℕ := {TFF_PULSES}\n\n"
            f"/-- Every pulse from `canon j`, `j < {TFF_PULSES}`. -/\n"
            f"theorem all_pulses (j : ℕ) (hhi : j < checkedPulses) : Pulse j := by\n"
            f"  change j < {TFF_PULSES} at hhi\n{proof}\n\nassert_standard_axioms all_pulses")
    write(ROOT / "DropperTFF" / "AllPulses.lean", imports,
          f"The dropper T flip-flop: every pulse from `canon j` for `j < {TFF_PULSES}`, joined.",
          ns, opens, body)


def clock():
    ns = "Redstone.Exhaustive.HopperClock"
    opens = ["Redstone.Theorems.ContainerSignal.HopperClock"]
    for items, period, periods, step in CLOCKS:
        clear(ROOT / "HopperClock" / f"Periods{items}")
        rs = ranges(0, periods - 1, step)
        for a, b in rs:
            body = []
            for j in range(a, b):
                ck = f"c{items}p{j}"
                cases = ["  · circuit_decide"]
                for i in range(1, period):
                    lv = f"(rules.runSchedule (List.take {i} sched{items}) start_{items}_{j})"
                    cases.append(
                        f"  · change observe {lv} = _ ∧\n      {lv}.overflow = false\n"
                        f"    rw [{ck}_run_{i}]\n    circuit_decide")
                body.append(
                    f"/-- The clock with {items} item{'s' if items > 1 else ''} at the start of"
                    f" period {j}. -/\n"
                    f"def start_{items}_{j} : Level := canon clock{items} {j}\n\n"
                    f"checkpoints {ck} := sched{items} from start_{items}_{j}\n\n"
                    f"theorem period_{items}_{j} : Period clock{items} {j} := by\n"
                    f"  refine ⟨?_, fun i hi => ?_⟩\n"
                    f"  · change rules.steps {period} start_{items}_{j} = _\n"
                    f"    rw [← Rules.runSchedule_idle, ← show sched{items} = .idle {period} from rfl,"
                    f" {ck}_run]\n"
                    f"    exact Level.eq_of_beqBlocks (by circuit_decide)\n"
                    f"  change i < {period} at hi\n"
                    f"  rw [steps_eq_take' (s := sched{items}) rfl (Nat.le_of_lt hi)]\n"
                    f"  interval_cases i\n" + "\n".join(cases) + "\n")
            names = [f"period_{items}_{j}" for j in range(a, b)]
            body.append(f"theorem periods_{items}_{a} (j : ℕ) (h1 : {a} ≤ j) (h2 : j < {b}) :\n"
                        f"    Period clock{items} j := by\n"
                        f"  interval_cases j\n  exacts [\n" + wrap(names) +
                        f"\n\nassert_standard_axioms periods_{items}_{a}")
            write(ROOT / "HopperClock" / f"Periods{items}" / f"P{a:04d}.lean",
                  ["Redstone.Props.Exhaustive.HopperClock.Basic"],
                  f"Etho's hopper clock with {items} item{'s' if items > 1 else ''}: the periods"
                  f" `{a} ≤ j < {b}` (`periods_{items}_{a}`).", ns, opens, "\n".join(body))
        imports = [f"Redstone.Props.Exhaustive.HopperClock.Periods{items}.P{a:04d}" for a, _ in rs]
        proof = join_cases("j", rs, lambda a: f"periods_{items}_{a}", "(Nat.zero_le j)")
        body = (f"/-- The number of periods checked with {items} item"
                f"{'s' if items > 1 else ''}. -/\n"
                f"def checked{items} : ℕ := {periods}\n\n"
                f"/-- Every period `j < {periods}` of the clock with {items} item"
                f"{'s' if items > 1 else ''}. -/\n"
                f"theorem all_periods_{items} (j : ℕ) (hhi : j < checked{items}) :"
                f" Period clock{items} j := by\n"
                f"  change j < {periods} at hhi\n{proof}\n\n"
                f"assert_standard_axioms all_periods_{items}")
        write(ROOT / "HopperClock" / f"AllPeriods{items}.lean", imports,
              f"Etho's hopper clock with {items} item{'s' if items > 1 else ''}: every period"
              f" `j < {periods}`, joined.", ns, opens, body)


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    if what in ("sorter", "all"):
        sorter()
    if what in ("tff", "all"):
        tff()
    if what in ("clock", "all"):
        clock()
