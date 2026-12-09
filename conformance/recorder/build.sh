#!/usr/bin/env bash
# Compiles the recorder against the game jar and its libraries and prints the directory of the
# build: $MC_HOME/recorder-build/<hash of the sources and the game jar> (never inside the repository). A build is
# kept per version of the sources, so that several checkouts (worktrees) with different recorders
# can record at the same time without using each other's classes.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$here/../minecraft/env.sh"

libs="$(find "$MC_LIBS" -name '*.jar' | sort | tr '\n' ':')"
# The sources, and the game jar and libraries they are compiled against.
hash="$( (cd "$here" && find src build.sh -type f | LC_ALL=C sort | xargs sha256sum; echo "$MC_GAME_JAR:$libs") | sha256sum | cut -c1-16)"
root="$MC_HOME/recorder-build"
out="$root/$hash"

if [ -f "$out/classpath" ]; then
  echo "$out"
  exit 0
fi

mkdir -p "$root"
# One build at a time; many agents may start at once.
exec 9>"$root/.lock"
flock 9
if [ -f "$out/classpath" ]; then
  echo "$out"
  exit 0
fi

tmp="$(mktemp -d "$root/build.XXXXXX")"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/classes"
javac -nowarn -Xlint:none -proc:none -d "$tmp/classes" -cp "$MC_GAME_JAR:$libs" $(find "$here/src" -name '*.java' | sort) >&2
printf 'Premain-Class: redstone.recorder.PatchRandomSupport\n' > "$tmp/manifest"
jar --create --file "$tmp/agent.jar" --manifest "$tmp/manifest" -C "$tmp/classes" redstone/recorder/PatchRandomSupport.class
printf '%s' "$out/classes:$MC_GAME_JAR:${libs%:}" > "$tmp/classpath"
rm -f "$tmp/manifest"
chmod 755 "$tmp"
mv "$tmp" "$out"
trap - EXIT
echo "$out"
