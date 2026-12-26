# Verification

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. Run the commands below from a checkout of the repository. All Python dependencies are part of the standard library.

## Pinned inputs

- Lean 4.37.1, as specified in [lean-toolchain](lean-toolchain).
- [Mathlib revision 58f6e1abecd1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and transitive dependencies in [lake-manifest.json](lake-manifest.json).
- The standard setup downloads dependencies and the corresponding prebuilt Mathlib cache. Preserve the manifest. Allow ample free disk space and memory for Mathlib.

## Build and inspect

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true verification/Statement.lean
lake env python3 verification/check.py
```

On Windows use `python` in place of `python3` if necessary. The environment variable `CHECK_JOBS` controls the number of modules checked in parallel by the Python script. The default is 1. Increasing this uses more memory. To limit Lake's own concurrency, set `LEAN_NUM_THREADS=2`.

The standalone audit performs these steps:

1. Resolve the imports between proof modules and compile all 24 in a new directory, treating warnings as errors. Earlier project build outputs are not used as inputs.
2. Check the 130 explicit axiom reports. The allowed names are `propext`, `Classical.choice` and `Quot.sound`. Counts are pinned to this version and include auxiliary results.
3. Compile the umbrella import and an explicit restatement in [Statement.lean](verification/Statement.lean). Check the four named reports for the three project entry points and the expanded formulation.
4. Replay the project declarations over an environment initialized with Mathlib. The replay permits one specific compiler-generated helper, `DirectionSeven.Recurrence.quotient._unsafe_rec`, to be skipped. It rejects new axioms and checks that the three theorem names are newly present.

For this version, expect 648 replayed local constants. This is a same-kernel replay. The Lean compiler, kernel and Mathlib environment are trusted inputs. No claims about unrelated papers, source originality or human review follow from these checks.

The [CI workflow](.github/workflows/verify.yml) runs the Lake build and verification on pushes to main and on pull requests. To reproduce an issue, include the commit, Lean version, operating system and first relevant error. Omit personal paths and credentials.
