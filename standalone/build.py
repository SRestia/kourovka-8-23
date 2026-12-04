"""Assemble the modular Lean sources into a directly checkable file."""

import argparse
import hashlib
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent / "proof"
OUTPUT = HERE / "Kovacs8_23.lean"
MODULES = (
    "Kovacs823", "KovacsForm", "KovacsGroups", "KovacsInstance", "KovacsExclude",
    "KovacsFinal", "KovacsOriginalAudit", "KovacsSolvable", "KovacsGeneration",
    "KovacsLamps", "KovacsFactorProperties",
)

AUDIT = """theorem StandaloneKovacsQuotients : ¬ KovacsOriginalAudit.LiteralQuestion := by
  intro all
  apply Kovacs823.counterexample
  intro A B _ _ hp
  rcases all A B ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mpr hp) with h | h
  · exact Or.inl ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mp h)
  · exact Or.inr ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mp h)

#print axioms Kovacs823.counterexample
#print axioms StandaloneKovacsQuotients
#print axioms Kovacs823.explicit_generators
#print axioms Kovacs823.explicit_infinite_solvable"""


def bundle():
    if {p.stem for p in PROOF.glob("*.lean")} != set(MODULES):
        raise SystemExit("The files in proof/ differ from the module list.")
    imports = []
    bodies = []
    seen = set()
    for module in MODULES:
        lines = (PROOF / f"{module}.lean").read_text(encoding="utf-8").splitlines()
        first = 0
        while first < len(lines) and lines[first].startswith("import "):
            for dep in lines[first].split()[1:]:
                if dep.startswith("Mathlib."):
                    if dep not in imports:
                        imports.append(dep)
                elif dep not in seen:
                    raise SystemExit(f"{module} imports {dep} before it is defined.")
            first += 1
        body = "\n".join(lines[first:]).strip()
        # This anonymous file-level section normally ends at the module boundary.
        if module == "KovacsGroups":
            body += "\n\nend"
        bodies.append(f"-- From proof/{module}.lean\n\n{body}")
        seen.add(module)
    header = "\n".join("import " + dep for dep in imports)
    return ("\n\n".join([header, *bodies, AUDIT]) + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the committed file")
    args = parser.parse_args()
    data = bundle()
    if args.check:
        if OUTPUT.read_bytes() != data:
            raise SystemExit("The committed standalone file differs from the modular sources.")
    else:
        OUTPUT.write_bytes(data)
    print(OUTPUT.name, hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
