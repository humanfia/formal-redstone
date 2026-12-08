#!/usr/bin/env bash
# Writes a scenario for every run that a theorem of formal/RedstoneProps talks about:
#
#   conformance/export/export.sh
#
# The theorems are those of the theorem modules: the modules of formal/RedstoneProps that
# modules.tsv does not list (check_coverage.py --list prints them). The script builds them and
# the runner, then elaborates Export.lean with one import per theorem module; see its module
# docstring. It loads every theorem module, so run it through Slurm on the cluster:
#
#   srun -c 4 --mem 32G conformance/export/export.sh
#
# The data are under conformance/data, or under the directory CONFORMANCE_DATA names. A scenario
# goes to scenarios/theorems, or to pending/scenarios/theorems when a scenario of that name is
# there already (one on which the model and the server disagree). Scenarios that no theorem
# gives any more are removed, with their traces. The script names the scenarios that are new or
# have changed: record those again with conformance/recorder/record.sh, then run this script once
# more, which compares frame 0 of every trace with the level of the theorem and writes the result
# to scenarios/theorems/INDEX.tsv (and what it could not export to NOT-EXPORTED.txt).
# readme.py then writes scenarios/theorems/README.md.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
data="$(cd "$root" && realpath -m "${CONFORMANCE_DATA:-conformance/data}")"
work="$here/.lake/theorems"
good="$data/scenarios/theorems"
pending="$data/pending/scenarios/theorems"
rm -rf "$work/out"
mkdir -p "$work/out" "$good" "$pending" "$data/traces/theorems" "$data/pending/traces/theorems"
python3 -I "$here/check_coverage.py" --list > "$work/modules.txt"
sed 's/^/import /' "$work/modules.txt" > "$work/imports.txt"
sed "/^-- THEOREM IMPORTS/r $work/imports.txt" "$here/Export.lean" > "$work/Export.lean"
cd "$here"
# shellcheck disable=SC2046
lake build Runner $(cat "$work/modules.txt")
THEOREM_SCENARIOS_OUT="$work/out" \
  THEOREM_TRACES="$data/traces/theorems:$data/pending/traces/theorems" \
  THEOREM_MODULES="$here/modules.tsv" \
  lake env lean -D maxRecDepth=100000 "$work/Export.lean" | tee "$work/export.log"
# What was not exported: generic lemmas (a run from an arbitrary level) and files without a run.
grep -E '^(SKIP|NO RUN)' "$work/export.log" | LC_ALL=C sort -u > "$work/out/NOT-EXPORTED.txt" || true

if [ -n "${EXPORT_DRY_RUN:-}" ]; then
  echo "dry run: the output is in $work/out"
  exit 0
fi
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
for pair in "$good:$data/traces/theorems" "$pending:$data/pending/traces/theorems"; do
  dir="${pair%%:*}"
  traces="${pair#*:}"
  for file in "$dir"/*.json; do
    [ -e "$file" ] || continue
    name="$(basename "$file" .json)"
    if [ ! -e "$work/out/$name.json" ]; then
      echo "removed: $file"
      rm -f "$file" "$traces/$name.trace.json"
    fi
  done
done
cp "$work/out/INDEX.tsv" "$work/out/NOT-EXPORTED.txt" "$good/"
echo "scenarios new or changed: $changed"
