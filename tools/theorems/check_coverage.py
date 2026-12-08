#!/usr/bin/env python3
"""Checks that every theorem file is covered by the scenarios of the real server.

    python3 tools/theorems/check_coverage.py

Every file under Redstone/Props/Theorems has to be named either in tests/scenarios/theorems/INDEX.tsv
(the column "modules": a run of one of its theorems is a scenario) or in
tests/scenarios/theorems/NOT-EXPORTED.txt (a line "NO RUN in <module>": the file states no run,
for instance an overview or a file of generic lemmas). A new theorem file that is in neither
was added without running tools/theorems/export.sh and recording its scenarios
(tools/record.sh). The check reads the two files only; it does not run Lean.
"""
import csv
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
SCENARIOS = ROOT / "tests" / "scenarios" / "theorems"


def module_of(path: pathlib.Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def main() -> int:
    files = sorted((ROOT / "Redstone" / "Props" / "Theorems").rglob("*.lean"))
    exported = set()
    with open(SCENARIOS / "INDEX.tsv", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            exported.update(row["modules"].split())
    no_run = set()
    for line in (SCENARIOS / "NOT-EXPORTED.txt").read_text().splitlines():
        if line.startswith("NO RUN in "):
            no_run.add(line[len("NO RUN in "):].strip())
    missing = [m for m in map(module_of, files) if m not in exported and m not in no_run]
    stale = sorted((exported | no_run) - set(map(module_of, files)))
    for m in missing:
        print(f"::error::{m} has no scenario in tests/scenarios/theorems/INDEX.tsv and is not in "
              "NOT-EXPORTED.txt: run tools/theorems/export.sh and record the new scenarios")
    for m in stale:
        print(f"::error::{m} is named in tests/scenarios/theorems but has no file any more: "
              "run tools/theorems/export.sh")
    if missing or stale:
        return 1
    print(f"{len(files)} theorem files, each with a scenario or listed as not exported")
    return 0


if __name__ == "__main__":
    sys.exit(main())
