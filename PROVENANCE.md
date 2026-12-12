# Provenance

Chris Ozols directed the project. GPT-6.3 Astra produced the mathematics and the original Lean development in [Astra963](Astra963). OpenAI Codex (GPT-6) packaged the repository and wrote the Formal Conjectures bridge and verification harness.

The balanced modular input comes from the cube-root construction for Erdős problem 1, formalized in Boris Alexeev’s repository and credited to GPT-6 Astra. [Alexeev repository](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e) · [Erdős #1 claim record](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0001/claims/2026_09_15_alexeev)

The [vendored problem file](FormalConjectures/ErdosProblems/963.lean) is byte-for-byte upstream at commit `9bc65daced6ad17f08f3fada894af359ce75c38b`, under [Apache-2.0](provenance/formal-conjectures/LICENSE). The local [compatibility module](FormalConjecturesUtil.lean) imports pinned Mathlib and accepts the upstream metadata attributes. Upstream at that commit builds with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Here the vendored file is compiled with the Lean and Mathlib versions in [TOOLCHAIN.json](TOOLCHAIN.json). Mathlib's definition of `AddDissociated` is the same at both Mathlib commits. The open problem stubs in the vendored module are upstream placeholders. The axiom audit checks the proof dependencies of all claimed results. [Pinned upstream source](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/ErdosProblems/963.lean)

The repository structure and verification workflow follow [Gyires permanent 4×4](https://github.com/cozuya/gyires-permanent-4x4/tree/c8b83784f2e1f9c55aa33d0a491e56fbb01fd109).
