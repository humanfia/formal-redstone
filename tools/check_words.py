#!/usr/bin/env python3
"""Reports missing proofs and rejects unchecked ones in the tracked files.

    python3 tools/check_words.py

The check reads the tracked files of the working tree and does not run Lean. It looks for two
kinds of line.

* A missing proof. A statement that is not proved yet may be written as a theorem whose proof
  is missing, but only in a file under `Redstone/Props/Problems`, the open problems: there these
  lines are reported and are not an error, and anywhere else they are an unchecked proof (below).
  Specifications, lemmas and theorems are complete. Each is printed as a warning
  (`::warning file=<path>,line=<n>::...`), followed by their number. GitHub shows only the
  first few warnings of a step next to their lines, so when the environment variable
  GITHUB_STEP_SUMMARY names a file, as in a job of GitHub Actions, the whole list is also
  appended to it in Markdown. The lines are those of the tracked `*.lean` files with

  - the whole word `sorry`, comments and docstrings included;
  - the tactic `stop`, which leaves the rest of a proof out, where it begins a line of code or
    follows `by`, `;`, `<;>` or a bullet, and the line ends there or goes on with a tactic
    (`stop` is also an ordinary name, as in `stop : Vec3` and `stop := stop + 1`, so other
    places are not read as the tactic);
  - `sorryAx` used by name in code.

* An unchecked proof. Each is printed as an error (`::error file=<path>,line=<n>::...`) and
  the check fails.

  - A missing proof, as above, in a tracked `*.lean` file outside `Redstone/Props/Problems`.

  - In the tracked `*.lean` files, comments included: the whole words `admit` and
    `native_decide`, and a line that begins with `axiom` (also after `private` or
    `protected`).
  - In the code of the tracked `*.lean` files: the keyword `axiom` anywhere. This finds an
    axiom after an attribute, after a docstring or another command on the same line, after
    `set_option ... in`, after several modifiers, and with its name on the next line.
  - In every tracked file but the documentation (`*.md`), the recordings of the server
    (`tests/scenarios`, `tests/traces`), this script and its tests, comments included: a way
    around the kernel (the option `debug.skipKernelTC`, which makes Lean accept a declaration
    without checking it and leaves no axiom behind, and the functions
    `addDeclWithoutChecking` and `addDeclCore`), and an option that puts a missing proof in
    the place of proofs without the word (`debug.byAsSorry`, `debug.proofAsSorry`,
    `debug.terminalTacticsAsSorry`). An option can be set on the command line of Lean and in
    `lakefile.toml` as well as in a Lean file, hence every file.

"Code" is a Lean file without its comments and without the contents of its string and
character literals (`code_only`). A sentence about axioms in a docstring is therefore not an
axiom, unless the line begins with the word.

So that the report lists real gaps only, a Lean file has the word `sorry` only where a proof is
missing; comments and docstrings say `sorryAx` or "a missing proof" instead.

What the check cannot see: a metaprogram that builds a declaration and adds it in a way not
named above, an axiom added by a metaprogram (`Declaration.axiomDecl`), and the tactic `stop`
in other places than those listed. For the modules that the CI builds, the axiom audit
(`tools/AxiomAudit.lean`) lists every declaration with a missing proof and rejects every axiom;
it cannot tell that the kernel was skipped.

Exit code: 0 when no unchecked proof was found (missing proofs under `Redstone/Props/Problems` or not), 1 when one was, 2 when
git could not be asked or a file could not be read.
"""
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]

# Where a pattern is looked for, as pathspecs of git: the Lean files, or every file that can
# configure or call Lean. That is every tracked file but the documentation, the recordings of
# the server (30000 files of data, which the test runner replays), this script and its tests.
LEAN = ("*.lean",)
ANYWHERE = (".", ":!*.md", ":!tests/scenarios", ":!tests/traces", ":!tools/check_words.py",
            ":!tools/test_check_words.py")

# The patterns that are read line by line, comments included, as arguments of `git grep`.
MISSING = ("-w", "-e", "sorry")
# The only directory in which a proof may be missing: the open problems.
PROBLEMS = "Redstone/Props/Problems/"
UNCHECKED = [
    ("`admit` or `native_decide`", ("-w", "-E", "-e", "admit|native_decide")),
    ("an axiom", ("-E", "-e", "^[[:space:]]*(private |protected )?axiom ")),
]
# The same for every file that can configure or call Lean; they are read in one pass.
AROUND = [
    ("a way around the kernel", "skipKernelTC|addDeclWithoutChecking|addDeclCore"),
    ("an option that puts a missing proof in the place of proofs", "[A-Za-z]AsSorry"),
]

# The patterns that are read in the code of a Lean file (`code_only`). A name is not the
# keyword when it is part of a longer name or follows a dot or a backquote.
BEFORE, AFTER = r"(?<![\w'!?.`])", r"(?![\w'!?])"
CODE_WORDS = ("axiom", "stop", "sorryAx")
AXIOM = re.compile(BEFORE + "axiom" + AFTER)
NAMED = re.compile(BEFORE + "sorryAx" + AFTER)
# The tactic: the first word of a line (a bullet may precede it), or after `by`, `;`, `<;>`
# or a bullet; and then the end of the line or the next tactic. `stop.x`, `stop : Vec3` and
# `stop := stop + 1` are a name.
STOP = re.compile(r"(?:^[ \t]*(?:[·.][ \t]*)?|" + BEFORE + r"by[ \t]+|;[ \t]*|<;>[ \t]*|·[ \t]*)"
                  r"stop(?=[ \t]*$|[ \t]+[\w(·<])", re.M)

RAW_STRING = re.compile(r'r(#*)"')
CHARACTER = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")

# The longest text of a line that is printed, and the most lines listed in the job summary.
TEXT_LIMIT = 200
SUMMARY_LIMIT = 100

Hit = tuple[str, int, str]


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


def shorten(text: str) -> str:
    text = text.strip()
    return text[:TEXT_LIMIT] + " ..." if len(text) > TEXT_LIMIT else text


def grep(*pattern: str, paths: tuple[str, ...] = LEAN) -> list[Hit]:
    """The lines of the tracked files under `paths` that match: path, line number and text."""
    # Lean files are read as text whatever they hold; elsewhere binary files are passed over.
    # `git grep` ends with 1 when it finds nothing, and with more when it fails.
    out = git("grep", "-n", "-z", "-a" if paths == LEAN else "-I", "--no-color", "--no-column",
              *pattern, "--", *paths, ok=(0, 1))
    hits = []
    for record in out.split(b"\n"):
        if not record:
            continue
        parts = record.split(b"\0", 2)
        if len(parts) != 3 or not parts[1].isdigit():
            raise GitError(f"cannot read a line of git grep: {record[:TEXT_LIMIT]!r}")
        path, line, text = (p.decode(errors="replace") for p in parts)
        hits.append((path, int(line), text.strip()))
    return hits


def around() -> list[tuple[str, Hit]]:
    """The lines that go around the kernel or the proofs, each with what it is."""
    found = []
    for hit in grep("-E", "-e", "|".join(pattern for _, pattern in AROUND), paths=ANYWHERE):
        what = next((what for what, pattern in AROUND if re.search(pattern, hit[2])), AROUND[0][0])
        found.append((what, hit))
    return found


def code_only(text: str) -> str:
    """The Lean source `text` with its comments, the contents of its string and character
    literals and the names in French quotes replaced by spaces. Line breaks stay, so every
    character keeps its line. The terms inside an interpolated string (`s!"{...}"`) are code.

    This is not the lexer of Lean. It reads `--` and `/-` as the start of a comment wherever
    they stand in code, takes a string for interpolated only after `!`, and a quote for the
    start of a character literal only when no name ends there."""
    out = list(text)
    n = len(text)

    def blank(a: int, b: int) -> None:
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    def in_name(k: int) -> bool:
        return k >= 0 and (text[k].isalnum() or text[k] in "_'!?")

    def string(i: int, interpolated: bool) -> int:
        """Blanks the string that opens at `i`; the position after it."""
        j = part = i + 1
        while j < n:
            ch = text[j]
            if ch == "\\":
                j += 2
            elif ch == '"':
                blank(part, j)
                return j + 1
            elif interpolated and ch == "{":
                blank(part, j)
                j = part = code(j + 1, True) + 1
            else:
                j += 1
        blank(part, n)
        return n

    def code(i: int, braced: bool) -> int:
        """Reads code from `i`: to the end, or to the brace that closes an interpolation."""
        depth = 0
        while i < n:
            ch = text[i]
            if text.startswith("--", i):
                j = text.find("\n", i)
                j = n if j < 0 else j
                blank(i, j)
                i = j
            elif text.startswith("/-", i):
                level, j = 1, i + 2
                while j < n and level:
                    if text.startswith("/-", j):
                        level, j = level + 1, j + 2
                    elif text.startswith("-/", j):
                        level, j = level - 1, j + 2
                    else:
                        j += 1
                blank(i, j)
                i = j
            elif ch == '"':
                i = string(i, i > 0 and text[i - 1] == "!")
            elif ch == "r" and not in_name(i - 1) and (raw := RAW_STRING.match(text, i)):
                close = '"' + raw.group(1)
                j = text.find(close, raw.end())
                j = n if j < 0 else j
                blank(raw.end(), j)
                i = min(n, j + len(close))
            elif ch == "'" and not in_name(i - 1) and (lit := CHARACTER.match(text, i)):
                blank(i + 1, lit.end() - 1)
                i = lit.end()
            elif ch == "«":
                j = text.find("»", i)
                j = n if j < 0 else j
                blank(i + 1, j)
                i = j + 1
            elif braced and ch == "{":
                depth, i = depth + 1, i + 1
            elif braced and ch == "}":
                if depth == 0:
                    return i
                depth, i = depth - 1, i + 1
            else:
                i += 1
        return n

    code(0, False)
    return "".join(out)


def scan(text: str) -> tuple[list[int], list[int]]:
    """The lines of the Lean source `text` whose code declares an axiom, and those whose code
    leaves a proof out without the word: the tactic `stop`, `sorryAx` by name."""
    bare = code_only(text)

    def line(position: int) -> int:
        return bare.count("\n", 0, position) + 1

    axioms = sorted({line(m.start()) for m in AXIOM.finditer(bare)})
    missing = sorted({line(m.start()) for m in NAMED.finditer(bare)}
                     | {line(m.end() - 1) for m in STOP.finditer(bare)})
    return axioms, missing


def read_code() -> tuple[list[Hit], list[Hit]]:
    """`scan` on every tracked Lean file that has one of its words at all."""
    words = [arg for word in CODE_WORDS for arg in ("-e", word)]
    names = git("grep", "-l", "-z", "-a", "-w", *words, "--", *LEAN, ok=(0, 1))
    axioms, missing = [], []
    for name in names.split(b"\0"):
        if not name:
            continue
        path = name.decode(errors="replace")
        try:
            text = (ROOT / os.fsdecode(name)).read_bytes().decode(errors="replace")
        except OSError as e:
            raise GitError(f"cannot read {path}: {e}") from e
        rows = text.split("\n")
        found = scan(text)
        axioms += [(path, n, rows[n - 1].strip()) for n in found[0]]
        missing += [(path, n, rows[n - 1].strip()) for n in found[1]]
    return axioms, missing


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


def summary(missing: list[Hit]) -> str:
    """The missing proofs as a section of the job summary."""
    out = ["### Missing proofs", "",
           f"A proof is missing on {lines(len(missing))} of the tracked Lean files: the word "
           "`sorry`, the tactic `stop`, or `sorryAx` by name. This is reported and does not "
           "fail the check.", ""]
    for path, line, text in missing[:SUMMARY_LIMIT]:
        out.append(f"- `{path}:{line}`: {code(shorten(text))}")
    if len(missing) > SUMMARY_LIMIT:
        out.append(f"- and {len(missing) - SUMMARY_LIMIT} more, in the log of the step")
    return "\n".join(out) + "\n\n"


def main() -> int:
    # Lean sources are full of symbols; a terminal that cannot show one gets an escape.
    sys.stdout.reconfigure(errors="backslashreplace")
    try:
        files = [f for f in git("ls-files", "-z", "--", *LEAN).split(b"\0") if f]
        if not files:
            raise GitError(f"no tracked Lean file under {ROOT}")
        in_code = read_code()
        # A line is listed once, under the first pattern that finds it.
        missing = sorted({(path, line): text
                          for path, line, text in in_code[1] + grep(*MISSING)}.items())
        missing = [(path, line, text) for (path, line), text in missing]
        unchecked: dict[tuple[str, int], tuple[str, str]] = {}
        for path, line, text in missing:
            if not path.startswith(PROBLEMS):
                unchecked[(path, line)] = (f"a missing proof outside {PROBLEMS}", text)
        missing = [hit for hit in missing if hit[0].startswith(PROBLEMS)]
        found = [(what, hit) for what, pattern in UNCHECKED for hit in grep(*pattern)]
        found += [("an axiom", hit) for hit in in_code[0]]
        for what, (path, line, text) in found + around():
            unchecked.setdefault((path, line), (what, text))
    except GitError as e:
        print(f"::error::{escape(str(e))}")
        return 2
    for path, line, text in missing:
        print(annotation("warning", path, line, f"missing proof: {shorten(text)}"))
    for (path, line), (what, text) in sorted(unchecked.items()):
        print(annotation("error", path, line, f"{what} is not allowed: {shorten(text)}"))
    if missing:
        print(f"{lines(len(missing))} with a missing proof (the word sorry, the tactic stop or "
              "sorryAx by name): reported, not an error")
        target = os.environ.get("GITHUB_STEP_SUMMARY")
        if target:
            try:
                with open(target, "a", encoding="utf-8") as f:
                    f.write(summary(missing))
            except OSError as e:
                print(f"the job summary was not written: {e}")
    if unchecked:
        print(f"{lines(len(unchecked))} with admit, native_decide, an axiom, a way around the "
              f"kernel, an option that leaves proofs out or a missing proof outside {PROBLEMS}: "
              "not allowed")
        return 1
    if not missing:
        print(f"{len(files)} tracked Lean files without a missing proof, and nothing that "
              "leaves a proof unchecked in them or in the files that configure Lean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
