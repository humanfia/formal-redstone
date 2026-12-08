#!/usr/bin/env python3
"""Tests of the word check, `tools/check_words.py`.

    python3 tools/test_check_words.py

`Code` and `Scan` test what the check takes for the code of a Lean file and what it finds
there. `Script` writes a small repository for every case, with a copy of the script in its
`tools`, and runs the copy: the exit code and the printed lines are those of the CI.

The Lean snippets with a way around the kernel, with an axiom and with the tactic that leaves
a proof out are the ones that Lean 4.37.0-rc1 was seen to accept (2026-12-07): the theorem
`1 = 2` with no axiom, the six axioms, and a theorem that depends on `sorryAx`.
"""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

import check_words
from check_words import code_only, scan

SCRIPT = pathlib.Path(check_words.__file__).resolve()

# Lean accepts every one of these lines as the declaration of an axiom.
AXIOMS = {
    "plain": "axiom a : True",
    "private": "private axiom a : True",
    "attribute": "@[simp] axiom a : (0 : Nat) = 0",
    "docstring": "/-- doc -/ axiom a : True",
    "name on the next line": "axiom\n  a : True",
    "after an option": "set_option autoImplicit false in axiom a : True",
    "after a command": "def x := 1 axiom a : True",
    "two modifiers": "private noncomputable axiom a : Nat",
    "in a quotation": "macro \"ax\" n:ident : command => `(axiom $n : False)",
}

# None of these declares an axiom.
NO_AXIOM = [
    "/-- Depends on an axiom of the model. -/\ndef x := 1",
    "-- the axiom Lean puts in place of a missing proof\ndef x := 1",
    "def x := 1 -- no axiom here",
    'def f : ConstantInfo → String\n  | .axiomInfo _ => "axiom"\n  | _ => ""',
    'def m (n : Nat) : String := s!"axiom audit: {n} is declared"',
    'def m (count : String → Nat) := s!"{count "axiom"} axioms"',
    "def x := `axiom",
    "def «axiom» := 1",
    "#print axioms x",
    "theorem axiom' : True := trivial",
    "def x := Foo.axiom",
]

# The tactic, on the line given.
STOPS = [
    ("theorem t : (1 : Nat) = 2 := by\n  stop\n  rfl", 2),
    ("theorem t : (1 : Nat) = 2 := by stop rfl", 1),
    ("theorem t : P := by\n  simp; stop\n  rfl", 2),
    ("theorem t : P := by\n  constructor\n  · stop\n    rfl", 3),
    ("theorem t : P := by\n  constructor <;> stop\n  rfl", 2),
    ("theorem t : P := by\n  intro h\n  stop simp at h", 3),
    ("theorem t : P := by\n  stop -- for now\n  rfl", 2),
]

# The name: the model has it for the end of a segment.
NO_STOP = [
    "def clip (s : Shape) (start stop : Vec3) : Bool :=\n  if start == stop then false else true",
    "structure Segment where\n  start : Vec3\n  stop : Vec3",
    "def f : Nat := Id.run do\n  let mut stop := 0\n  stop := stop + 1\n  return stop",
    "def dx (start stop : Vec3) :=\n  stop.x - start.x",
    "def g (start stop : Vec3) :=\n  lerp a\n    stop.x start.x",
    "/-- The walk does not stop here.\nstop is a word. -/\ndef x := 1",
    "-- stop\ndef x := 1",
    'def commands := ["stop", "stopsound"]',
]


class Code(unittest.TestCase):
    def test_keeps_the_shape(self):
        text = 'def x := "a\nb" -- c\n/- d\n-/ def y := \'"\'\n'
        bare = code_only(text)
        self.assertEqual(len(bare), len(text))
        self.assertEqual([i for i, ch in enumerate(bare) if ch == "\n"],
                         [i for i, ch in enumerate(text) if ch == "\n"])

    def test_comments(self):
        self.assertEqual(code_only("a -- b\nc"), "a     \nc")
        self.assertEqual(code_only("a /- b /- c -/ d -/ e"), "a" + " " * 19 + "e")
        self.assertEqual(code_only("/-- doc -/ e"), " " * 11 + "e")
        self.assertEqual(code_only("a /- never closed"), "a" + " " * 16)

    def test_strings(self):
        self.assertEqual(code_only('a "b" c'), 'a " " c')
        self.assertEqual(code_only(r'a "b \" c" d'), 'a "' + " " * 6 + '" d')
        self.assertEqual(code_only('a "-- b" c'), 'a "    " c')
        self.assertEqual(code_only('a "b\nc" d'), 'a " \n " d')

    def test_interpolated_strings(self):
        # The term between the braces is code, the string inside it is not.
        self.assertEqual(code_only('s!"a {f "b"} c" d'), 's!"  {f " "}  " d')
        self.assertEqual(code_only('s!"a {x.map fun y => {y with z := 1}} c"'),
                         's!"  {x.map fun y => {y with z := 1}}  "')
        self.assertEqual(code_only(r's!"a \{ b" c'), 's!"' + " " * 6 + '" c')
        # Without `!` a brace is a character of the string.
        self.assertEqual(code_only('"a { b" c'), '"' + " " * 5 + '" c')

    def test_raw_strings(self):
        self.assertEqual(code_only('r"\\" a'), 'r" " a')
        self.assertEqual(code_only('r#"a "b" c"# d'), 'r#"' + " " * 7 + '"# d')
        self.assertEqual(code_only('for "a" b'), 'for " " b')

    def test_characters_and_names(self):
        self.assertEqual(code_only("a '\"' b \"c\""), "a ' ' b \" \"")
        self.assertEqual(code_only(r"a '\'' b"), "a '  ' b")
        self.assertEqual(code_only("x' \"a\" y'' \"b\""), "x' \" \" y'' \" \"")
        self.assertEqual(code_only("f '' s \"a\""), "f '' s \" \"")
        self.assertEqual(code_only("«a b» c"), "«   » c")


class Scan(unittest.TestCase):
    def test_axioms(self):
        for name, text in AXIOMS.items():
            with self.subTest(name):
                self.assertEqual(scan(text), ([1], []))
        self.assertEqual(scan("def x := 1\n\n  axiom a : True\naxiom b : True"), ([3, 4], []))

    def test_no_axiom(self):
        for text in NO_AXIOM:
            with self.subTest(text):
                self.assertEqual(scan(text), ([], []))

    def test_axiom_after_a_raw_string(self):
        self.assertEqual(scan('def s := r"\\"\naxiom a : True'), ([2], []))

    def test_stop(self):
        for text, line in STOPS:
            with self.subTest(text):
                self.assertEqual(scan(text), ([], [line]))

    def test_no_stop(self):
        for text in NO_STOP:
            with self.subTest(text):
                self.assertEqual(scan(text), ([], []))

    def test_sorryAx_by_name(self):
        self.assertEqual(scan("theorem t : False :=\n  sorryAx _ false"), ([], [2]))
        self.assertEqual(scan("def unfinished (n : Name) := n == ``sorryAx"), ([], []))
        self.assertEqual(scan('def s := "sorryAx" -- sorryAx'), ([], []))


class Script(unittest.TestCase):
    def check(self, files: dict[str, str], repository: bool = True,
              summary: bool = False) -> tuple[int, str, str]:
        """Runs a copy of the script in a new repository with `files`: the exit code, what it
        printed and what it wrote to the job summary."""
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp) / "repository"
            (root / "tools").mkdir(parents=True)
            shutil.copy(SCRIPT, root / "tools" / "check_words.py")
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text + "\n", encoding="utf-8")
            env = {k: v for k, v in os.environ.items()
                   if k != "GITHUB_STEP_SUMMARY" and not k.startswith("GIT_")}
            env["GIT_CEILING_DIRECTORIES"] = tmp
            if repository:
                for args in (["init", "-q"], ["add", "-A"]):
                    subprocess.run(["git", *args], cwd=root, env=env, check=True,
                                   capture_output=True)
            target = pathlib.Path(tmp) / "summary.md"
            if summary:
                env["GITHUB_STEP_SUMMARY"] = str(target)
            run = subprocess.run([sys.executable, str(root / "tools" / "check_words.py")],
                                 env=env, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(run.stderr, "")
            return (run.returncode, run.stdout,
                    target.read_text(encoding="utf-8") if target.exists() else "")

    def test_clean(self):
        code, out, _ = self.check({"A.lean": "theorem t : True := trivial"})
        self.assertEqual(code, 0)
        self.assertNotIn("::", out)
        self.assertIn("1 tracked Lean files", out)

    def test_missing_proofs_are_reported(self):
        files = {"Redstone/Props/Problems/A.lean": "theorem t : (1 : Nat) = 2 := sorry",
                 "Redstone/Props/Problems/B/C.lean": "theorem u : (1 : Nat) = 2 := by\n  stop\n  rfl",
                 "Redstone/Props/Problems/D.lean": "theorem v : False :=\n  sorryAx _ false"}
        code, out, summary = self.check(files, summary=True)
        self.assertEqual(code, 0)
        self.assertIn("::warning file=Redstone/Props/Problems/A.lean,line=1::missing proof: theorem t",
                      out)
        self.assertIn("::warning file=Redstone/Props/Problems/B/C.lean,line=2::missing proof: stop",
                      out)
        self.assertIn("::warning file=Redstone/Props/Problems/D.lean,line=2::missing proof: sorryAx _ "
                      "false", out)
        self.assertNotIn("::error", out)
        self.assertIn("3 lines with a missing proof", out)
        self.assertIn("### Missing proofs", summary)
        self.assertIn("- `Redstone/Props/Problems/B/C.lean:2`: `stop`", summary)

    def test_missing_proofs_outside_problems_fail(self):
        cases = {
            "Redstone/Defs/Spec/A.lean": "theorem t : (1 : Nat) = 2 := sorry",
            "Redstone/Props/Theorems/A.lean": "theorem u : (1 : Nat) = 2 := by\n  stop\n  rfl",
            "Redstone/Props/Lemmas/A.lean": "theorem v : False :=\n  sorryAx _ false",
            "A.lean": "def x : Nat := sorry",
            "Redstone/ProblemsOld/A.lean": "theorem t : (1 : Nat) = 2 := sorry",
        }
        for name, text in cases.items():
            with self.subTest(name):
                code, out, _ = self.check({name: text})
                self.assertEqual(code, 1, out)
                self.assertIn(f"::error file={name},line=", out)
                self.assertIn("a missing proof outside Redstone/Props/Problems/", out)
                self.assertNotIn("::warning", out)

    def test_unchecked_lean(self):
        cases = {name: text for name, text in AXIOMS.items()}
        cases |= {
            "admit": "theorem t : False := by admit",
            "native_decide": "theorem t : (1 : Nat) = 1 := by native_decide",
            "kernel skipped": "set_option debug.skipKernelTC true in\n"
                              "theorem wrong : (1 : Nat) = 2 := by decide +kernel",
            "kernel skipped by a function": "def add := Lean.Kernel.Environment."
                                            "addDeclWithoutChecking",
            "kernel check switched off": "def add (env : Environment) (d : Declaration) := "
                                         "env.addDeclCore 0 0 d none false",
            "terms by tactics left out": "set_option debug.byAsSorry true in\n"
                                         "theorem u : (1 : Nat) = 2 := by decide",
            "proofs left out": "set_option debug.proofAsSorry true",
            "terminal tactics left out": "set_option debug.terminalTacticsAsSorry true",
            "in a comment": "-- set_option debug.skipKernelTC true",
        }
        for name, text in cases.items():
            with self.subTest(name):
                code, out, _ = self.check({"A.lean": text})
                self.assertEqual(code, 1, out)
                self.assertIn("::error file=A.lean,line=1::", out)
                self.assertNotIn("::warning", out)

    def test_unchecked_configuration(self):
        clean = {"A.lean": "theorem t : True := trivial"}
        cases = {
            "lakefile.toml": 'leanOptions = ["debug.skipKernelTC=true"]',
            ".github/workflows/ci.yml": "run: lake build -- -D debug.skipKernelTC=true",
            "tools/build.sh": "lean -D debug.proofAsSorry=true \"$1\"",
            "lean-args": "-Ddebug.byAsSorry=true",
        }
        for name, text in cases.items():
            with self.subTest(name):
                code, out, _ = self.check(clean | {name: text})
                self.assertEqual(code, 1, out)
                self.assertIn(f"::error file={name},line=1::", out)

    def test_documentation_and_recordings_are_not_read(self):
        text = "debug.skipKernelTC, debug.byAsSorry"
        files = {"A.lean": "theorem t : True := trivial", "README.md": text,
                 "docs/proofs.md": text, "tests/scenarios/a/b.json": text,
                 "tests/traces/a/b.json": text, "tools/test_check_words.py": text}
        code, out, _ = self.check(files)
        self.assertEqual(code, 0, out)
        self.assertNotIn("::", out)

    def test_prose_and_names_are_not_reported(self):
        files = {f"A{i}.lean": text for i, text in enumerate(NO_AXIOM + NO_STOP)}
        code, out, _ = self.check(files)
        self.assertEqual(code, 0, out)
        self.assertNotIn("::", out)

    def test_a_line_is_reported_once(self):
        code, out, _ = self.check({"Redstone/Props/Problems/A.lean": "axiom a : False -- sorry"})
        self.assertEqual(code, 1)
        self.assertEqual(out.count("::error"), 1)
        self.assertEqual(out.count("::warning"), 1)

    def test_git_cannot_be_asked(self):
        code, out, _ = self.check({"A.lean": "theorem t : True := trivial"}, repository=False)
        self.assertEqual(code, 2)
        self.assertIn("::error::", out)
        code, out, _ = self.check({"notes.txt": "nothing"})
        self.assertEqual(code, 2)
        self.assertIn("no tracked Lean file", out)


if __name__ == "__main__":
    unittest.main()
