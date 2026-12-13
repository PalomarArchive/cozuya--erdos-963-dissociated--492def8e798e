# Formal Conjectures PR draft

This draft changes `FormalConjectures/ErdosProblems/963.lean` upstream. With the snippets below applied, and a placeholder address of the required shape in place of `<Palomar entry url>`, the edited file built without errors or warnings in a checkout of upstream `main` at commit `fcc65ae968f10a4a6309eeb2197d2f566f4d41c4` (Lean 4.33.1, upstream's prebuilt Mathlib files). That was a one-off job on this repository's pull request 3, [run 49041984426](https://github.com/cozuya/erdos-963-dissociated/actions/runs/49041984426). It built this one file, with the checks that run while the file elaborates, and not upstream's whole CI. The `formal_proof` attribute checks the shape of the address, not whether the entry exists, so the placeholder proves nothing about the entry: every `<Palomar entry url>` still has to become the real entry address. This repository itself builds the vendored problem file with Lean 4.35.0 and a compatibility module that has no `formal_proof` attribute. Upstream moves, so build the edited file again in an upstream checkout before opening the PR.

## Steps for the submitter before opening the PR

These come from upstream `CONTRIBUTING.md`.

1. Sign the Google Contributor License Agreement.
2. Open an upstream issue describing the planned contribution, and link the PR to it.
3. Register the proof with the Palomar registry. Upstream requires a new `formal_proof` link on a `research solved` statement to be a Palomar entry address of the form `https://palomar-registry.org/entry.html?id=...`. A GitHub permalink fails the linter. Replace every `<Palomar entry url>` below with the entry address. This repository carries the files the registry checks: [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean), [comparator.json](comparator.json) and [formalization.yaml](formalization.yaml). The challenge states part (i) with the answer unfolded and the five variants below with the same statements, under the names `Erdos963.erdos963_asymptotic`, `erdos963_plus`, `erdos963_floor`, `erdos963_second`, `f_bounds` and `erdos963_three`.
4. In an upstream checkout, run `lake exe cache get` and `lake build`, and check that the embedded links resolve.

## Part (i): fill in the answer

Upstream states part (i) as a value question with the unknown `erdos_963.parts.i.answer`. The upstream convention is to fill in the definition, leave the statement unchanged, and mark it solved. Replace

```lean
def erdos_963.parts.i.answer : ℕ → ℝ := sorry
```

with

```lean
noncomputable def erdos_963.parts.i.answer : ℕ → ℝ := fun n ↦ Real.logb 2 n
```

and change the attribute line of `erdos_963.parts.i` from

```lean
@[category research open, question value, AMS 5 11]
```

to

```lean
@[category research solved, question value, AMS 5 11,
  formal_proof using lean4 at "<Palomar entry url>"]
```

The statement and its `sorry` body stay as they are. `Verification.erdos963_asymptotic` proves the statement with the answer unfolded. The leading asymptotic was already implied by earlier results, as [PRIOR_ART.md](PRIOR_ART.md) records, so the PR description says so.

## New variants

Insert these declarations inside `namespace Erdos963`. The `sorry` bodies follow the upstream convention for externally formalized statements.

```lean
/-- For every fixed $m$, the bound $f(n)\geq \lfloor\log_2 n\rfloor + m$ holds for all
sufficiently large $n$. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "<Palomar entry url>"]
theorem erdos_963.variants.plus (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n + m ≤ f n := by
  sorry

/-- The bound $f(n)\geq \lfloor\log_2 n\rfloor$ holds whenever
$\lfloor\log_2 n\rfloor\geq 2^{163}+3$. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "<Palomar entry url>"]
theorem erdos_963.variants.floor {n : ℕ} (hn : 2 ^ 163 + 3 ≤ Nat.log 2 n) :
    Nat.log 2 n ≤ f n := by
  sorry

/-- With $L=\log_2 n$ and $J=\log_2 L$, for every $\varepsilon>0$ and all sufficiently large $n$,
$L+(1/3-\varepsilon)J\leq f(n)\leq L+(1/2+\varepsilon)J$. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "<Palomar entry url>"]
theorem erdos_963.variants.second (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.logb 2 n
      let J := Real.logb 2 L
      L + (1 / 3 - ε) * J ≤ (f n : ℝ) ∧
        (f n : ℝ) ≤ L + (1 / 2 + ε) * J := by
  sorry

/-- With $L=\log_2 n$ and $J=\log_2 L$, if $\lfloor\log_2 n\rfloor\geq 2^{164}$ then
$L+J/3-4\log_2 J-60\leq f(n)\leq L+J/2+4$. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "<Palomar entry url>"]
theorem erdos_963.variants.f_bounds {n : ℕ} (hn : 2 ^ 164 ≤ Nat.log 2 n) :
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    L + J / 3 - 4 * Real.logb 2 J - 60 ≤ (f n : ℝ) ∧
      (f n : ℝ) ≤ L + J / 2 + 4 := by
  sorry

/-- For every $n$, $f(n)\geq \lfloor\log_2 n\rfloor - 3$. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "<Palomar entry url>"]
theorem erdos_963.variants.within_three (n : ℕ) : Nat.log 2 n ≤ f n + 3 := by
  sorry

```

Three variants from the earlier draft are left out. The eventual floor bound is `erdos_963.variants.plus 0`. The divergence of $f(n)-\log_2 n$ follows from `erdos_963.variants.second`. The asymptotic equivalence is now part (i). All three remain proved in [Verification.lean](Verification.lean) as `erdos963_eventually`, `erdos963_difference` and `erdos963_asymptotic`.

## PR description

**Title** Add Lean-verified second-order estimates for Erdős problem 963

This PR fills in the answer $\log_2 n$ for part (i) and marks it solved. The leading asymptotic was already implied by earlier results. It also adds solved variants: every fixed gain over the floor logarithm eventually, the floor bound with an explicit threshold, the second-order bounds in eventual and explicit form, and a lower bound within three of the floor logarithm at every cardinality. They use the existing `Erdos963.f` on arbitrary finite real sets. The proof repository proves definitional equality with its internal extremal function and checks the resulting theorem signatures against the vendored upstream definition.

The all-positive-integer floor bound in part (ii) and the positive-real variant remain open. The local Lean audit checks the proofs using only `propext`, `Classical.choice`, and `Quot.sound`.

Chris Ozols directed the work. GPT-6.3 Astra produced the mathematics and Lean. The lower-bound argument builds on the Erdős #1 cube-root construction credited to GPT-6 Astra in Boris Alexeev’s repository.

**AI disclosure.** Claude Code revised the proposed declarations and drafted the PR description. OpenAI Codex wrote the proof repository’s Formal Conjectures bridge and verification harness, reviewed the submission draft, and added this disclosure.
