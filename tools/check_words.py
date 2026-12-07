#!/usr/bin/env python3
"""Reports missing proofs and rejects unchecked ones in every tracked Lean file.

    python3 tools/check_words.py

The check reads the tracked `*.lean` files of the working tree with `git grep`, comments and
docstrings included, and does not run Lean. It looks for two kinds of line.

* A missing proof: the whole word `sorry`. A statement that is not proved yet may be written as
  a theorem whose proof is missing, so these lines are reported and are not an error. Each is
  printed as a warning (`::warning file=<path>,line=<n>::...`), followed by their number.
  GitHub shows only the first few warnings of a step next to their lines, so when the
  environment variable GITHUB_STEP_SUMMARY names a file, as in a job of GitHub Actions, the
  whole list is also appended to it in Markdown.
* An unchecked proof: the whole words `admit` and `native_decide`, and a line that declares an
  axiom (`axiom ...`, also after `private` or `protected`). Each is printed as an error
  (`::error file=<path>,line=<n>::...`) and the check fails.

So that the report lists real gaps only, a Lean file has the word `sorry` only where a proof is
missing; comments and docstrings say `sorryAx` or "a missing proof" instead.

Exit code: 0 when no unchecked proof was found (missing proofs or not), 1 when one was, 2 when
git could not be asked.
"""
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]

# The patterns, as arguments of `git grep`.
MISSING = ("-w", "-e", "sorry")
UNCHECKED = [
    ("`admit` or `native_decide`", ("-w", "-E", "-e", "admit|native_decide")),
    ("an axiom", ("-E", "-e", "^[[:space:]]*(private |protected )?axiom ")),
]

# The longest text of a line that is printed, and the most lines listed in the job summary.
TEXT_LIMIT = 200
SUMMARY_LIMIT = 100


class GitError(Exception):
    pass


def git(*args: str, ok: tuple[int, ...] = (0,)) -> bytes:
    """The output of a git command run at the root of the repository."""
    try:
        run = subprocess.run(["git", *args], cwd=ROOT, capture_output=True)
    except OSError as e:
        raise GitError(f"cannot run git: {e}") from e
    if run.returncode not in ok:
        raise GitError(f"git {args[0]} failed ({run.returncode}): "
                       + run.stderr.decode(errors="replace").strip())
    return run.stdout


def grep(*pattern: str) -> list[tuple[str, int, str]]:
    """The lines of the tracked `*.lean` files that match: path, line number and text."""
    # `git grep` ends with 1 when it finds nothing, and with more when it fails.
    out = git("grep", "-n", "-z", "-a", "--no-color", "--no-column", *pattern, "--", "*.lean",
              ok=(0, 1))
    hits = []
    for record in out.split(b"\n"):
        if not record:
            continue
        parts = record.split(b"\0", 2)
        if len(parts) != 3 or not parts[1].isdigit():
            raise GitError(f"cannot read a line of git grep: {record[:TEXT_LIMIT]!r}")
        path, line, text = (p.decode(errors="replace") for p in parts)
        text = text.strip()
        if len(text) > TEXT_LIMIT:
            text = text[:TEXT_LIMIT] + " ..."
        hits.append((path, int(line), text))
    return hits


def escape(text: str, prop: bool = False) -> str:
    """Escapes the message of a GitHub workflow command, or the value of one of its
    properties."""
    text = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    if prop:
        text = text.replace(":", "%3A").replace(",", "%2C")
    return text


def annotation(level: str, path: str, line: int, message: str) -> str:
    return f"::{level} file={escape(path, prop=True)},line={line}::{escape(message)}"


def code(text: str) -> str:
    """`text` as inline code in Markdown, whatever backquotes it has."""
    if "`" not in text:
        return f"`{text}`"
    fence = "`" * (max(map(len, re.findall("`+", text))) + 1)
    return f"{fence} {text} {fence}"


def lines(n: int) -> str:
    return "1 line" if n == 1 else f"{n} lines"


def summary(missing: list[tuple[str, int, str]]) -> str:
    """The missing proofs as a section of the job summary."""
    out = ["### Missing proofs", "",
           f"The word `sorry` is on {lines(len(missing))} of the tracked Lean files: a proof "
           "is missing there. This is reported and does not fail the check.", ""]
    for path, line, text in missing[:SUMMARY_LIMIT]:
        out.append(f"- `{path}:{line}`: {code(text)}")
    if len(missing) > SUMMARY_LIMIT:
        out.append(f"- and {len(missing) - SUMMARY_LIMIT} more, in the log of the step")
    return "\n".join(out) + "\n\n"


def main() -> int:
    # Lean sources are full of symbols; a terminal that cannot show one gets an escape.
    sys.stdout.reconfigure(errors="backslashreplace")
    try:
        files = [f for f in git("ls-files", "-z", "--", "*.lean").split(b"\0") if f]
        if not files:
            raise GitError(f"no tracked Lean file under {ROOT}")
        missing = grep(*MISSING)
        unchecked = [(what, hit) for what, pattern in UNCHECKED for hit in grep(*pattern)]
    except GitError as e:
        print(f"::error::{escape(str(e))}")
        return 2
    for path, line, text in missing:
        print(annotation("warning", path, line, f"missing proof: {text}"))
    for what, (path, line, text) in unchecked:
        print(annotation("error", path, line, f"{what} is not allowed: {text}"))
    if missing:
        print(f"{lines(len(missing))} with a missing proof (the word sorry): reported, "
              "not an error")
        target = os.environ.get("GITHUB_STEP_SUMMARY")
        if target:
            try:
                with open(target, "a", encoding="utf-8") as f:
                    f.write(summary(missing))
            except OSError as e:
                print(f"the job summary was not written: {e}")
    if unchecked:
        found = {(path, line) for _, (path, line, _) in unchecked}
        print(f"{lines(len(found))} with admit, native_decide or an axiom: not allowed")
        return 1
    if not missing:
        print(f"{len(files)} tracked Lean files without sorry, admit, native_decide or axiom")
    return 0


if __name__ == "__main__":
    sys.exit(main())
