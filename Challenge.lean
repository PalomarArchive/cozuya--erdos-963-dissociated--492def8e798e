module

public import Mathlib

/-!
# Erdős problem 963: challenge statements

The statements proved in this repository, with every proof left as `sorry`. This file imports
Mathlib only. `Solution.lean` proves the same declarations, and `comparator.json` lists them.

The definition of `Erdos963.f` and its docstring are copied from the Formal Conjectures problem
file `FormalConjectures/ErdosProblems/963.lean` at commit
`9bc65daced6ad17f08f3fada894af359ce75c38b` (Copyright 2026 The Formal Conjectures Authors,
Apache-2.0). The proof development uses that file unchanged, so the two definitions are the same
term.

*References:*
- [erdosproblems.com/963](https://www.erdosproblems.com/963)
- [Er65] Erdős, P., *Extremal problems in number theory*. Proc. Sympos. Pure Math., Vol. VIII
  (1965), 181-189.

A set `B` of real numbers is dissociated if all sums over its finite subsets are distinct. This is
`AddDissociated` in Mathlib.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos963

/-- $f(n)$ is the largest $k$ such that every set $A\subset\mathbb{R}$ with $n$ elements has a
dissociated subset with at least $k$ elements. The set of such $k$ contains $0$ (take the empty
subset) and is bounded by $n$, so `sSup` is a true maximum. The set $A$ may contain $0$, which
can never belong to a dissociated set. For $n = 0$ the value is $0$. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ A : Finset ℝ, A.card = n →
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)}

/-- The surplus of $f(n)$ over $\log_2 n$ tends to infinity. -/
theorem erdos963_difference :
    Tendsto (fun n : ℕ => (f n : ℝ) - Real.logb 2 n) atTop atTop := by
  sorry

/-- With $L=\log_2 n$ and $J=\log_2 L$, for every $\varepsilon>0$ and all sufficiently large $n$,
$L+(1/3-\varepsilon)J\leq f(n)\leq L+(1/2+\varepsilon)J$. -/
theorem erdos963_second (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.logb 2 n
      let J := Real.logb 2 L
      L + (1 / 3 - ε) * J ≤ (f n : ℝ) ∧
        (f n : ℝ) ≤ L + (1 / 2 + ε) * J := by
  sorry

/-- With $L=\log_2 n$ and $J=\log_2 L$, if $\lfloor\log_2 n\rfloor\geq 2^{164}$ then
$L+J/3-4\log_2 J-60\leq f(n)\leq L+J/2+4$. -/
theorem f_bounds {n : ℕ} (hn : 2^164 ≤ Nat.log 2 n) :
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    L + J / 3 - 4 * Real.logb 2 J - 60 ≤ (f n : ℝ) ∧
      (f n : ℝ) ≤ L + J / 2 + 4 := by
  sorry

/-- For every fixed $m$, the bound $f(n)\geq \lfloor\log_2 n\rfloor + m$ holds for all
sufficiently large $n$. -/
theorem erdos963_plus (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n + m ≤ f n := by
  sorry

/-- The bound $f(n)\geq \lfloor\log_2 n\rfloor$ holds whenever
$\lfloor\log_2 n\rfloor\geq 2^{163}+3$, that is, for every $n\geq 2^{2^{163}+3}$. -/
theorem erdos963_floor {n : ℕ} (hlog : 2^163 + 3 ≤ Nat.log 2 n) :
    Nat.log 2 n ≤ f n := by
  sorry

/-- For every $n$, $f(n)\geq \lfloor\log_2 n\rfloor - 3$. -/
theorem erdos963_three (n : ℕ) : Nat.log 2 n ≤ f n + 3 := by
  sorry

/-- $f(n)\sim\log_2 n$. This leading asymptotic was already implied by earlier results; it is
stated here because it answers the first part of the problem as Formal Conjectures poses it. -/
theorem erdos963_asymptotic :
    (fun n : ℕ => (f n : ℝ)) ~[atTop] (fun n : ℕ => Real.logb 2 n) := by
  sorry

end Erdos963
