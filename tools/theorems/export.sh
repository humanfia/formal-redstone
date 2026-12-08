#!/usr/bin/env bash
# Writes a scenario for every run that a theorem under Redstone/Props/Theorems talks about:
#
#   tools/theorems/export.sh
#
# The library has to be built (`lake build`). The work is done by tools/theorems/Export.lean,
# which is elaborated with one import per theorem file; see its module docstring. It loads every
# theorem file, so run it through Slurm on the cluster:
#
#   srun -c 4 --mem 32G tools/theorems/export.sh
#
# A scenario goes to tests/scenarios/theorems, or to tests/pending/scenarios/theorems when a
# scenario of that name is there already (one on which the model and the server disagree).
# Scenarios that no theorem gives any more are removed, with their traces. The script names the
# scenarios that are new or have changed: record those again with tools/record.sh, then run this
# script once more, which compares frame 0 of every trace with the level of the theorem and
# writes the result to tests/scenarios/theorems/INDEX.tsv (and what it could not export to
# NOT-EXPORTED.txt). tools/theorems/readme.py then writes tests/scenarios/theorems/README.md.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=.lake/theorems
good=tests/scenarios/theorems
pending=tests/pending/scenarios/theorems
rm -rf "$work/out"
mkdir -p "$work/out" "$good" "$pending" tests/traces/theorems tests/pending/traces/theorems
find Redstone/Props/Theorems -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g; s/^/import /' > "$work/imports.txt"
sed "/^-- THEOREM IMPORTS/r $work/imports.txt" tools/theorems/Export.lean > "$work/Export.lean"
THEOREM_SCENARIOS_OUT="$work/out" lake env lean -D maxRecDepth=100000 "$work/Export.lean" | tee "$work/export.log"
# What was not exported: generic lemmas (a run from an arbitrary level) and files without a run.
grep -E '^(SKIP|NO RUN)' "$work/export.log" | LC_ALL=C sort -u > "$work/out/NOT-EXPORTED.txt" || true

changed=0
for file in "$work"/out/*.json; do
  name="$(basename "$file")"
  if [ -e "$pending/$name" ]; then target="$pending/$name"; else target="$good/$name"; fi
  if ! cmp -s "$file" "$target"; then
    echo "to record: $target"
    cp "$file" "$target"
    changed=$((changed + 1))
  fi
done
for dir in "$good" "$pending"; do
  for file in "$dir"/*.json; do
    [ -e "$file" ] || continue
    name="$(basename "$file" .json)"
    if [ ! -e "$work/out/$name.json" ]; then
      echo "removed: $file"
      rm -f "$file" "${dir/scenarios/traces}/$name.trace.json"
    fi
  done
done
cp "$work/out/INDEX.tsv" "$work/out/NOT-EXPORTED.txt" "$good/"
echo "scenarios new or changed: $changed"
