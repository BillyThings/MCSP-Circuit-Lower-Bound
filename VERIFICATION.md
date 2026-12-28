# Source provenance and verification scope

## Source snapshot

The 127 Lean proof modules and the replay driver are byte-for-byte copies of the corresponding sources in the frozen Step 5.26 archive. The archive's SHA-256 digest is `d111d401ce72cd932bc8d8612b12e82cc25201a7e5e59745a87d83f687d2ca49`. That digest identifies the earlier ZIP, which had a different directory layout. [SHA256SUMS.txt](SHA256SUMS.txt) records the individual files in this source snapshot, excluding the checksum list itself.

* The 62 modules previously under `Rev27` are at the root and in `MCSP613/`.
* The other 65 proof modules are in `Audit/`. The library declares the original module names so imports are unchanged.
* `ReplayFinal.lean` and `CheckFinal.py` are unchanged. `Verify.lean` is a new read-only entry point for displaying statements and axioms.
* The root Lake configuration builds both libraries. The manifest uses Mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its eight dependency revisions. No prebuilt outputs, external dependencies or machine-specific launchers are distributed here.

## Local test

A Linux test with Lean 4.19.0 rebuilt all 127 modules in a clean project output directory. The verification entry point and replay completed successfully. The optional finite Python checks also passed.

The test used cached external Lean libraries. An initial offline dependency build stopped at ProofWidgets because its frontend assets were missing. For the project rebuild only, the test copy used the cached external modules directly in place of Lake fetching and building the external dependency. Both library definitions, source files and default targets were unchanged. `Verify.lean` also ran with the release configuration and local path overrides for the pinned external packages, producing identical output. The remaining installation check is a fresh online clone with the standard cache download and no overrides. The Windows build of this layout has yet to be tested.

## Kernel replay

The replay imported the nonproject dependencies, checked that this environment was free of project modules, and replayed the safe, total project declarations in dependency order. It compared 17 repeated theorem entries, excluded 1,869 unsafe declarations and one partial declaration, and checked 105 named theorem targets. The transitive axiom set was `propext`, `Quot.sound` and `Classical.choice`.

```text
Kernel replay passed for Final526.fixed
Kernel replay passed for Final526.full
```

The two lines above are excerpts. The final summary was

```text
PASS - 127 modules, 2802 distinct safe total declarations, 105 target theorems.
```

This is a second check using Lean's own kernel. It relies on the Lean toolchain and external environment. Independent reproduction, a review of the mathematical definitions and comparison with prior work remain valuable.
