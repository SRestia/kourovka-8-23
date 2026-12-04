# Independent Lean checks

The two Lean files in this directory restate the mathematical claims against the release proof. They were written for a separate Linux review and preserved byte for byte. From the repository root, after building the pinned project, run the commands below. They print the versions, the universe-polymorphic statement and all 17 axiom reports. [Project build instructions](../BUILD.md)

```sh
lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env lean -DwarningAsError=true verification/Independent823.lean
lake env lean -DwarningAsError=true verification/IndependentGenerators823.lean
```

The recorded run used Linux x86-64, Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The eleven project modules were rebuilt from source into an empty build directory using cached, revision-checked dependencies. Both files then typechecked with warnings treated as errors. Each of the 17 declarations reported exactly `propext`, `Classical.choice` and `Quot.sound`. [Recorded Linux output](independent-linux.txt)

| Question | What to inspect |
| --- | --- |
| Does “section” mean the quotient of a subgroup by one of its own normal subgroups? | `SectionIso` writes out that definition. `iso_iff_epi` proves its equivalence to the existence of a surjection from a subgroup. [Independent823.lean](Independent823.lean) |
| Which groups does the negation cover? | `originalSmall` expands the subgroup-surjection statement in `Type 0`. `originalAllUniverses` transports the concrete witnesses along group isomorphisms into any prescribed pair of type universes and negates the quotient formulation there. `orderCheck` checks that the target has order 18. [Independent823.lean](Independent823.lean) |
| Are the factors infinite and solvable? | `A_onto_Z` and `B_onto_Z` prove both height maps onto the infinite cyclic group are surjective. `infiniteA`, `infiniteB` and `extraSolvable` check both properties on the concrete factors. [Independent823.lean](Independent823.lean) |
| Do the generator statements refer to those same factors? | `checkExactPair` checks the two pairs by coordinate. `sameWitness` records generation inside each factor together with the section in their product and its exclusion in both factors. [IndependentGenerators823.lean](IndependentGenerators823.lean) |

For the distinction between the initial derivation, manuscript review and machine checking, see the [proof development and review record](provenance-and-review.md).
