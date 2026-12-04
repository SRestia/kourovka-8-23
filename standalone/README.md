# Single-file Lean proof

[Kovacs8_23.lean](Kovacs8_23.lean) contains all eleven research modules, followed by a direct check of the normal-quotient formulation and the axiom audits. Its imports come from mathlib. To reconstruct it or verify it against the modular files, run these commands from the repository root with the pinned dependencies installed.

```sh
python3 standalone/build.py --check
lake env lean -DwarningAsError=true standalone/Kovacs8_23.lean
```

Omit `--check` to regenerate the file. On Windows, use `python` if that is the name of your Python 3 interpreter. [Full build and replay instructions](../BUILD.md)
