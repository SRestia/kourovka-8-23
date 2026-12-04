"""Rebuild the proof sources and check both formulations of Kourovka problem 8.23."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ("Kovacs823", "KovacsForm", "KovacsGroups", "KovacsInstance",
           "KovacsExclude", "KovacsFinal", "KovacsOriginalAudit")
CHECKS = ("Kovacs823.counterexample", "CheckedEpimorphisms", "CheckedQuotients")
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
SOURCE_HASHES = {
    "Kovacs823": "e18af0730f5cc525d309fc73c87299d6300c9de7a06e5c8cf2c64828916bcfd1",
    "KovacsForm": "19b39b5e8f82264e892efd79428e99ce8e81eeadcb1d1f77de343a2b390ce342",
    "KovacsGroups": "42f1600867780b3f6fb3745ed16c2b07c4510924d1fd7f17a233c681bc14b3d5",
    "KovacsInstance": "3d9371cb505c39a0844ae53ca65ab971ba2376e16c34a58f2da438e35136523b",
    "KovacsExclude": "0310f79fa28575705d05bb108113a56b4bc227953da02756a7b38e967b090afd",
    "KovacsFinal": "6a760464091357c8ca0ce31150700c218c9e608662deb8675d3375dc7b1d2878",
    "KovacsOriginalAudit": "5dc4c8e229dde1017258c65cc01dff99aaddcf69b4f9e4c6b21e05a8ef3c14bb",
    "KovacsSolvable": "00d86b7543f940f1885c5b9614c0b8a39dc30f5230d69eefbe309dfe1b17f091",
    "KovacsGeneration": "432c349dc4909e776156e03ea5fae8cbe070d0bdce14ce93050f01977c99c3c4",
    "KovacsLamps": "023ee5b83049ca3eb0f6dffb3a9394404572695237b3bbddbcaa75b127fb2797",
    "KovacsFactorProperties": "9d811cf4f24b13fc5075607f2135a64bd595afb8cb19ef021c762376dee10bd8",
}

STATEMENTS = """import KovacsFinal
import KovacsOriginalAudit

theorem CheckedEpimorphisms :
    ¬ (∀ (A B : Type) [Group A] [Group B],
        (∃ S : Subgroup (A × B), ∃ f : S →* DihedralGroup 9, Function.Surjective f) →
        (∃ S : Subgroup A, ∃ f : S →* DihedralGroup 9, Function.Surjective f) ∨
        (∃ S : Subgroup B, ∃ f : S →* DihedralGroup 9, Function.Surjective f)) :=
  Kovacs823.counterexample

theorem CheckedQuotients : ¬ KovacsOriginalAudit.LiteralQuestion := by
  intro hall
  apply CheckedEpimorphisms
  intro A B _ _ hp
  rcases hall A B ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mpr hp) with h | h
  · exact Or.inl ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mp h)
  · exact Or.inr ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mp h)
"""

PROPERTY_STATEMENTS = """
open KovacsGroups KovacsInstance KovacsGeneration in
theorem CheckedGenerators :
    Subgroup.closure {lamp 0, time 1} = A model ∧
    Subgroup.closure {lamp 1, time 1} = B model := Kovacs823.explicit_generators

open KovacsGroups KovacsInstance in
theorem CheckedFactorProperties :
    (Infinite (A model) ∧ Group.IsSolvable (A model)) ∧
    (Infinite (B model) ∧ Group.IsSolvable (B model)) :=
  Kovacs823.explicit_infinite_solvable
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--properties", action="store_true",
                        help="also verify infinitude, solvability and the two displayed generators")
    args = parser.parse_args()
    modules, checks, statements = MODULES, CHECKS, STATEMENTS
    if args.properties:
        modules += ("KovacsSolvable", "KovacsGeneration", "KovacsLamps", "KovacsFactorProperties")
        checks += ("Kovacs823.explicit_generators", "Kovacs823.explicit_infinite_solvable",
                   "CheckedGenerators", "CheckedFactorProperties")
        statements = "import KovacsFactorProperties\n" + statements + PROPERTY_STATEMENTS
    lean = shutil.which("lean")
    if not lean or not os.environ.get("LEAN_PATH"):
        sys.exit("Run this validator inside the pinned lake env.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    pkgroot = (ROOT / manifest["packagesDir"]).resolve()
    lock = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    for package in manifest["packages"]:
        checkout = (pkgroot / package["name"]).resolve()
        rev = subprocess.check_output(
            ["git", "-c", f"safe.directory={checkout.as_posix()}", "-C", str(checkout),
             "rev-parse", "HEAD"], text=True,
        ).strip()
        if rev != package["rev"]:
            sys.exit(f"Revision mismatch for {package['name']}: {rev}")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if lock != MATHLIB_COMMIT or LEAN_COMMIT not in version:
        sys.exit(f"Unrecognized dependency versions: {version}, mathlib {lock}")
    print(version, "mathlib " + lock, sep="\n", flush=True)
    with tempfile.TemporaryDirectory(prefix="kourovka823-clean-") as work:
        build = Path(work)
        env = os.environ.copy()
        # Resolve before changing cwd. Each package may itself be a symlink.
        allowed = {(pkgroot / p["name"] / ".lake/build/lib/lean").resolve()
                   for p in manifest["packages"]}
        paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
        deps = [p for p in paths if p in allowed]
        if (pkgroot / "mathlib/.lake/build/lib/lean").resolve() not in deps:
            sys.exit("The Lake environment does not contain the pinned mathlib checkout.")
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [build, *deps])

        def run(*args, should_pass=True):
            proc = subprocess.run([lean, "-DwarningAsError=true", *args],
                                  cwd=build, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            if should_pass and proc.returncode != 0:
                sys.exit(proc.stdout)
            return proc

        for module in modules:
            src = module + ".lean"
            contents = (ROOT / "proof" / src).read_bytes()
            digest = hashlib.sha256(contents).hexdigest()
            if digest != SOURCE_HASHES[module]:
                sys.exit(f"Source hash mismatch for {src}: {digest}")
            (build/src).write_bytes(contents)
            run("-o", module+".olean", src)
            print(src, digest, flush=True)
        commands = "\n".join("#print axioms "+name for name in checks)
        (build/"Audit.lean").write_text(statements + commands + "\n", encoding="utf-8")
        output = run("Audit.lean").stdout
        for name in checks:
            m = re.search(r"'" + re.escape(name) +
                          r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                          output)
            if m is None:
                sys.exit("Missing axiom report: " + output)
            axioms = {s.strip() for s in (m[1] or "").split(",") if s.strip()}
            if not axioms <= STANDARD:
                sys.exit(f"Unexpected axioms in {name}: {axioms-STANDARD}")
            print(name, sorted(axioms), flush=True)

        negative = """import Kovacs823
example : ¬ Kovacs823.OriginalQuestion.{0,0} := Kovacs823.negate_of_concrete_factors
"""
        (build/"Negative.lean").write_text(negative, encoding="utf-8")
        control = run("Negative.lean", should_pass=False)
        if control.returncode == 0 or "type mismatch" not in control.stdout.lower():
            sys.exit("Negative control did not report the expected type mismatch: " + control.stdout)
        print("Negative control rejected the conditional assembly lemma. Both original statements checked.")


if __name__ == "__main__":
    main()
