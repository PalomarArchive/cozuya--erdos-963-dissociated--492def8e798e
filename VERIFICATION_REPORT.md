# Verification and statement correspondence

`./verify.sh` checks the Lean revision and locked dependency revisions, verifies the source hashes, and rebuilds all local Lean modules from source. It uses the pinned Mathlib build cache. The workflow runs the same entry point. The [Astra963](Astra963) development contains 59 Lean modules, including the all-size proof and its final import list. The verifier also checks that every Lean file in the repository uses Lean's module system and stays within 10,000 lines.

The original statements and the restatements in [Verification.lean](Verification.lean) are checked against independent signatures in [scripts/ExactStatements.lean](scripts/ExactStatements.lean). The imported Formal Conjectures source is the exact pinned file. Its definition takes the supremum of the sizes guaranteed uniformly over `Finset ℝ`, which is definitionally equal to `Astra963.f`.

The explicit floor threshold is checked as `2^163 + 3 ≤ Nat.log 2 n` and in the equivalent power form with a symbolic exponent. Taking that exponent to be $2^{163}+3$ gives the README's cardinality threshold. The symbolic form avoids asking Lean's kernel to evaluate a natural power with an exponent of that size.

The [axiom audit](scripts/PrintAxioms.lean) lists the transitive proof dependencies of the main theorems. The audit covers 34 declarations from Astra963, 10 declarations in the Formal Conjectures bridge and the 7 declarations of [Solution.lean](Solution.lean). The verifier rejects a missing result and any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The vendored file emits warnings for upstream open-problem placeholders. The audit checks that the verified results have no dependency on those placeholders.

`./scripts/comparator.sh` runs Lean's `lake comparator` on [comparator.json](comparator.json). It checks that each of the seven theorems has the same statement in [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean), including the definition of `f` that the statements use, that their proofs depend only on the three permitted axioms, and that Lean's kernel and the bundled NanoDa and con-ron kernels accept them. The workflow runs it after `./verify.sh`.

The local run used `./verify.sh --replay`. It rechecks all local Astra963 modules with Lean's kernel, then replays `Astra963.Three` and its imported declarations in a fresh environment. The signature checks also spell out the subset-sum condition and the strict positive-real size bound. Independent human review is pending.

## Local evidence

The checked-in files record the local run at release v1.0.0, before the Lean files were moved to the module system. That port added header lines, one import and `@[no_expose]` on two definitions, as [PROVENANCE.md](PROVENANCE.md) records, and edited no statement or proof. The workflow reruns the full check, with the comparator, on every commit and keeps its transcripts as a run artifact.

- [Verification transcript](evidence/verification.log)
- [Kernel axiom output](evidence/kernel-check.log)
- [Machine-readable run metadata](evidence/verification.json)
- [Source hashes](SOURCE_SHA256SUMS)
