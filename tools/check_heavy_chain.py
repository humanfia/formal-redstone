#!/usr/bin/env python3
"""Checks the heavy-chain rule of Redstone/Props/Proof/README.md ("What it costs").

A proof file whose kernel evaluation needs several GB of memory is *heavy*. All heavy files of
the repository have to form one chain of imports, so that Lake never checks two of them at the
same time. A heavy file says so by importing the heavy file before it on a line under a
comment that starts with `-- Heavy chain:`:

    -- Heavy chain: imported only so that the memory-heavy files are checked one after the
    -- other; see "What it costs" in `Redstone/Props/Proof/README.md`.
    import Redstone.Props.Theorems.Basics.RSLatch

This script reads those comments in every tracked `.lean` file and fails unless

* every such comment is followed by an import of a file that exists;
* no file is imported under that comment by two files (the chain does not branch);
* the files so linked form one chain: exactly one of them (the first) has no such comment.

It prints the chain, first file first; the last one is the file a new heavy file imports.

    python3 tools/check_heavy_chain.py
"""
import os
import re
import subprocess
import sys

MARKER = "-- Heavy chain:"


def lean_files(root):
    try:
        out = subprocess.run(["git", "ls-files", "*.lean"], cwd=root, check=True,
                             capture_output=True, text=True).stdout
        return [f for f in out.splitlines() if f]
    except (OSError, subprocess.CalledProcessError):
        found = []
        for top in ("Redstone",):
            for directory, _, names in os.walk(os.path.join(root, top)):
                for name in names:
                    if name.endswith(".lean"):
                        found.append(os.path.relpath(os.path.join(directory, name), root))
        return sorted(found)


IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)")


def header(path):
    """The lines of a file up to the end of its imports, without block comments."""
    lines = []
    depth = 0  # nesting of `/- ... -/`
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if depth == 0 and s.startswith("/-") and not s.startswith("/-!") \
                    and not s.startswith("/--"):
                depth = 1
                s = s[2:]
            if depth > 0:
                depth += s.count("/-") - s.count("-/")
                continue
            if s and not (IMPORT.match(s) or s.startswith("--") or s == "module"):
                break
            lines.append(s)
    return lines


def predecessors(path):
    """The modules a file imports under a heavy-chain comment, and what is wrong with them."""
    lines = header(path)
    preds, errors = [], []
    i = 0
    while i < len(lines):
        if lines[i].startswith(MARKER):
            j = i + 1
            while j < len(lines) and lines[j].startswith("--") and not lines[j].startswith(MARKER):
                j += 1
            m = IMPORT.match(lines[j]) if j < len(lines) else None
            if m:
                preds.append(m.group(1))
            else:
                errors.append("the comment `%s` is not followed by an import" % MARKER)
            i = j
        else:
            i += 1
    return preds, errors


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    errors = []
    before = {}  # heavy file -> the file it imports under the comment
    for f in lean_files(root):
        preds, errs = predecessors(os.path.join(root, f))
        errors += ["%s: %s" % (f, e) for e in errs]
        if len(preds) > 1:
            errors.append("%s: imports %d files under `%s`; a heavy file imports one"
                          % (f, len(preds), MARKER))
        for module in preds[:1]:
            target = module.replace(".", "/") + ".lean"
            if not os.path.isfile(os.path.join(root, target)):
                errors.append("%s: imports %s under `%s`, which is no file" % (f, module, MARKER))
            before[f] = target
    after = {}
    for f, target in sorted(before.items()):
        if target in after:
            errors.append("%s and %s both import %s under `%s`: two heavy files that are not on "
                          "one chain. Move one of them behind the end of the chain."
                          % (after[target], f, target, MARKER))
        else:
            after[target] = f
    heads = sorted(set(before.values()) - set(before))
    if before and len(heads) != 1:
        errors.append("the heavy files form %d chains, starting at %s; they have to form one"
                      % (len(heads), ", ".join(heads)))
    if errors:
        for e in errors:
            print("error: " + e, file=sys.stderr)
        return 1
    if not before:
        print("no heavy file")
        return 0
    chain = [heads[0]]
    while chain[-1] in after:
        chain.append(after[chain[-1]])
    if len(chain) != len(before) + 1:
        print("error: the heavy files do not form one chain (a cycle of imports?)", file=sys.stderr)
        return 1
    print("heavy chain, %d files:" % len(chain))
    for f in chain:
        print("  " + f)
    print("end of the chain (a new heavy file imports it): " + chain[-1])
    return 0


if __name__ == "__main__":
    sys.exit(main())
