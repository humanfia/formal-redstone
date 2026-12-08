#!/usr/bin/env python3
"""Says whether the library RedstoneExhaustive was built on the sources it would be built on now.

    python3 tools/exhaustive/stamp.py check            # CI: a warning when it is stale
    python3 tools/exhaustive/stamp.py check --strict   # the same, and exit 1 when it is stale
    python3 tools/exhaustive/stamp.py files            # the files it depends on, one a line
    python3 tools/exhaustive/stamp.py write            # after a full build that succeeded

The library is not built by CI (Redstone/Props/Proof/README.md, "Exhaustive theorems"). What it
depends on is its *closure*: Redstone/Props/Exhaustive.lean and every file of Redstone/Props/Exhaustive,
every file of Redstone that one of them imports, directly or not, and the files that fix the
toolchain and Mathlib
(lean-toolchain, lake-manifest.json, lakefile.toml). Mathlib itself is fixed by the manifest.

Redstone/Props/Exhaustive/BUILT_AT records the commit on which `lake build RedstoneExhaustive` last
succeeded and the git object id of every file of the closure at that commit (the files of
each directory of Redstone/Props/Exhaustive, such as FourBitAdder or ItemSorter, as one id made of
theirs, `Redstone/Props/Exhaustive/<directory>/**`, to keep the stamp short and still say which part
of the library changed). `check` compares that
with the working tree, so it needs no history: a shallow checkout is enough. It names every
file that changed, was added to the closure or left it.

`write` records HEAD and the closure as it is in the working tree; run it only on a clean
working tree at the commit the full build succeeded on.
"""
import hashlib
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIBRARY = "Redstone/Props/Exhaustive"  # the directory of the library RedstoneExhaustive
STAMP = ROOT / LIBRARY / "BUILT_AT"
FIXED = ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]
HEADER_LINE = re.compile(r"^\s*(module|prelude)?\s*$")
IMPORT_LINE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$")


def blob_id(path):
    """The git object id of the file, as `git hash-object` computes it."""
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def module_path(name):
    """The file of a module of this repository, or None for a module of a package."""
    path = ROOT / (name.replace(".", "/") + ".lean")
    return path if path.is_file() else None


def imports(path):
    """The modules the header of a Lean file imports."""
    found = []
    in_comment = False
    for line in path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if in_comment:
            in_comment = "-/" not in stripped
            continue
        if stripped.startswith("/-"):
            in_comment = "-/" not in stripped[2:]
            continue
        if stripped.startswith("--") or HEADER_LINE.match(line):
            continue
        m = IMPORT_LINE.match(line)
        if not m:
            break
        found.extend(m.group(1).split())
    return found


def closure():
    """The files of the closure, relative to the root, sorted."""
    todo = sorted((ROOT / LIBRARY).rglob("*.lean"))
    if (ROOT / (LIBRARY + ".lean")).is_file():
        todo.append(ROOT / (LIBRARY + ".lean"))
    seen = set()
    while todo:
        path = todo.pop()
        rel = path.relative_to(ROOT).as_posix()
        if rel in seen:
            continue
        seen.add(rel)
        for name in imports(path):
            dep = module_path(name)
            if dep is not None:
                todo.append(dep)
    return sorted(seen) + [f for f in FIXED if (ROOT / f).is_file()]


def entries():
    """The stamp entries of the working tree: path -> object id."""
    out = {}
    parts = {}
    for rel in closure():
        oid = blob_id(ROOT / rel)
        if rel.startswith(LIBRARY + "/"):
            depth = LIBRARY.count("/") + 2
            part = "/".join(rel.split("/")[:depth])
            key = part + "/**" if part != rel else rel
            parts.setdefault(key, hashlib.sha1()).update(f"{oid} {rel}\n".encode())
        else:
            out[rel] = oid
    for key, digest in parts.items():
        out[key] = digest.hexdigest()
    return out


def read_stamp():
    commit, recorded = None, {}
    for line in STAMP.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        key, value = line.split(None, 1)
        if key == "commit":
            commit = value.strip()
        else:
            recorded[value.strip()] = key
    return commit, recorded


def check(strict):
    if not STAMP.is_file():
        print(f"::warning file={STAMP.relative_to(ROOT)}::no stamp: the exhaustive library "
              "has no recorded build")
        return 1 if strict else 0
    commit, recorded = read_stamp()
    now = entries()
    changed = sorted(p for p in now if p in recorded and recorded[p] != now[p])
    added = sorted(p for p in now if p not in recorded)
    removed = sorted(p for p in recorded if p not in now)
    if not (changed or added or removed):
        print(f"The exhaustive library was built on these sources (commit {commit}).")
        return 0
    stale = [("changed", changed), ("new in the closure", added), ("left the closure", removed)]
    detail = "; ".join(f"{what}: {', '.join(ps)}" for what, ps in stale if ps)
    print(f"::warning file=Redstone/Props/Exhaustive/BUILT_AT::RedstoneExhaustive is stale: it was last "
          f"built on {commit}, and {len(changed) + len(added) + len(removed)} files of its "
          f"closure differ since ({detail}). Rebuild it on the cluster and run "
          "`python3 tools/exhaustive/stamp.py write` (Redstone/Props/Proof/README.md, "
          "\"Exhaustive theorems\").")
    return 1 if strict else 0


def write():
    status = subprocess.run(["git", "status", "--porcelain", "--", *closure()], cwd=ROOT,
                            capture_output=True, text=True, check=True).stdout
    if status.strip():
        sys.exit("stamp.py: files of the closure have changes that are not committed:\n" + status)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True,
                          text=True, check=True).stdout.strip()
    lines = [
        "# The sources on which `lake build RedstoneExhaustive` last succeeded, written by",
        "# `python3 tools/exhaustive/stamp.py write`; CI compares them with the tree.",
        "# Each line: the git object id of a file, and its path. `Redstone/Props/Exhaustive/<dir>/**` is",
        "# one id for all files of that directory (tools/exhaustive/stamp.py says how it is made).",
        f"commit {head}",
    ]
    lines += [f"{oid} {rel}" for rel, oid in sorted(entries().items())]
    STAMP.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"wrote {STAMP.relative_to(ROOT)} at {head}")


def main():
    args = sys.argv[1:]
    if args[:1] == ["check"] and set(args[1:]) <= {"--strict"}:
        sys.exit(check("--strict" in args))
    if args == ["files"]:
        print("\n".join(closure()))
        return
    if args == ["write"]:
        write()
        return
    sys.exit(__doc__)


if __name__ == "__main__":
    main()
