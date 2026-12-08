#!/usr/bin/env python3
"""Checks that every theorem module is covered by the scenarios of the real server.

    python3 conformance/export/check_coverage.py          # the check
    python3 conformance/export/check_coverage.py --list   # the theorem modules, one per line

The theorem modules are the modules of formal/RedstoneProps that conformance/export/modules.tsv
does not list (that file names the generic lemmas, the proof foundation, the specifications and
the exhaustive entries). Every theorem module has to be named either in
scenarios/theorems/INDEX.tsv (the column "modules": a run of one of its theorems is a scenario) or
in scenarios/theorems/NOT-EXPORTED.txt (a line "NO RUN in <module>": the module states no run,
for instance a layout shared by other modules). A new theorem module that is in neither was
added without running conformance/export/export.sh and recording its scenarios
(conformance/recorder/record.sh). The check reads the files only; it does not run Lean.

The data are under conformance/data, or under the directory CONFORMANCE_DATA names (relative to
the root of the repository).
"""
import csv
import os
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
PROPS = ROOT / "formal" / "RedstoneProps"
KINDS = pathlib.Path(__file__).resolve().parent / "modules.tsv"
DATA = ROOT / os.environ.get("CONFORMANCE_DATA", "conformance/data")
SCENARIOS = DATA / "scenarios" / "theorems"


def module_of(path: pathlib.Path) -> str:
    """The module of a file of formal/RedstoneProps: its path below the package, with dots."""
    return ".".join(path.relative_to(PROPS).with_suffix("").parts)


def kinds() -> list[tuple[str, str]]:
    out = []
    for line in KINDS.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        module, kind = line.split("\t")
        out.append((module.strip(), kind.strip()))
    return out


def theorem_modules() -> list[str]:
    """Every module of formal/RedstoneProps that modules.tsv does not list. A line of the kind
    `exhaustive` covers the entry and its parts."""
    listed = kinds()

    def is_listed(m: str) -> bool:
        return any(m == k or (kind == "exhaustive" and m.startswith(k + "."))
                   for k, kind in listed)

    files = sorted((PROPS / "RedstoneProps").rglob("*.lean"))
    return [m for m in map(module_of, files) if not is_listed(m)]


def main() -> int:
    if sys.argv[1:] == ["--list"]:
        print("\n".join(theorem_modules()))
        return 0
    if sys.argv[1:]:
        print(__doc__, file=sys.stderr)
        return 2
    modules = theorem_modules()
    exported = set()
    with open(SCENARIOS / "INDEX.tsv", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            exported.update(row["modules"].split())
    no_run = set()
    for line in (SCENARIOS / "NOT-EXPORTED.txt").read_text().splitlines():
        if line.startswith("NO RUN in "):
            no_run.add(line[len("NO RUN in "):].strip())
    missing = [m for m in modules if m not in exported and m not in no_run]
    stale = sorted((exported | no_run) - set(modules))
    for m in missing:
        print(f"::error::{m} has no scenario in {SCENARIOS / 'INDEX.tsv'} and is not in "
              "NOT-EXPORTED.txt: run conformance/export/export.sh and record the new scenarios")
    for m in stale:
        print(f"::error::{m} is named in {SCENARIOS} but is not a theorem module any more: "
              "run conformance/export/export.sh")
    if missing or stale:
        return 1
    print(f"{len(modules)} theorem modules, each with a scenario or listed as not exported")
    return 0


if __name__ == "__main__":
    sys.exit(main())
