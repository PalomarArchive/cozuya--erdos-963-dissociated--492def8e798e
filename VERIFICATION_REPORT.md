# Verification and statement correspondence

`./verify.sh` checks the Lean revision and locked dependency revisions, verifies the source hashes, and rebuilds all local Lean modules from source. It uses the pinned Mathlib build cache. The workflow runs the same entry point. The [Astra963](Astra963) development contains 59 Lean modules, including the all-size proof and its final import list.

The original statements and the restatements in [Verification.lean](Verification.lean) are checked against independent signatures in [scripts/ExactStatements.lean](scripts/ExactStatements.lean). The imported Formal Conjectures source is the exact pinned file. Its definition takes the supremum of the sizes guaranteed uniformly over `Finset ℝ`, which is definitionally equal to `Astra963.f`.

The explicit floor threshold is checked as `2^163 + 3 ≤ Nat.log 2 n` and in the equivalent power form with a symbolic exponent. Taking that exponent to be $2^{163}+3$ gives the README's cardinality threshold. The symbolic form avoids asking Lean's kernel to evaluate a natural power with an exponent of that size.

The [axiom audit](scripts/PrintAxioms.lean) lists the transitive proof dependencies of the main theorems. The audit covers 34 declarations from Astra963 and 10 declarations in the Formal Conjectures bridge. The verifier rejects a missing result and any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The vendored file emits warnings for upstream open-problem placeholders. The audit checks that the verified results have no dependency on those placeholders.

The local run used `./verify.sh --replay`. It rechecks all local Astra963 modules with Lean's kernel, then replays `Astra963.Three` and its imported declarations in a fresh environment. The signature checks also spell out the subset-sum condition and the strict positive-real size bound. Independent human review is pending.

## Local evidence

- [Verification transcript](evidence/verification.log)
- [Kernel axiom output](evidence/kernel-check.log)
- [Machine-readable run metadata](evidence/verification.json)
- [Source hashes](SOURCE_SHA256SUMS)
