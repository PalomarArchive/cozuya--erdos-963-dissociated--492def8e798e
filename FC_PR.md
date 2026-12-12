# Formal Conjectures PR draft

Insert these declarations inside `namespace Erdos963` in `FormalConjectures/ErdosProblems/963.lean`. The `<repo url>` placeholders are for the future public permalink to `Verification.lean`. The `sorry` bodies follow the upstream convention for externally formalized statements.

```lean
/-- The floor-logarithm lower bound holds for all sufficiently large cardinalities. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at "<repo url>"]
theorem erdos_963.variants.eventually :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n ≤ f n := by
  sorry

/-- Every fixed additive gain over the floor logarithm holds eventually. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at "<repo url>"]
theorem erdos_963.variants.plus (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n + m ≤ f n := by
  sorry

/-- An explicit threshold for the floor-logarithm lower bound. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at "<repo url>"]
theorem erdos_963.variants.floor {n : ℕ} (hn : 2^163 + 3 ≤ Nat.log 2 n) :
    Nat.log 2 n ≤ f n := by
  sorry

/-- The gap between the extremal function and the base-two logarithm diverges. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at "<repo url>"]
theorem erdos_963.variants.difference :
    Tendsto (fun n : ℕ => (f n : ℝ) - Real.logb 2 n) atTop atTop := by
  sorry

/-- Second-order lower and upper bounds with coefficients one third and one half. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at "<repo url>"]
theorem erdos_963.variants.second (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.logb 2 n
      let J := Real.logb 2 L
      L + (1 / 3 - ε) * J ≤ (f n : ℝ) ∧
        (f n : ℝ) ≤ L + (1 / 2 + ε) * J := by
  sorry

/-- Explicit two-sided bounds when the floor logarithm is at least two to the power 164. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at "<repo url>"]
theorem erdos_963.variants.f_bounds {n : ℕ} (hn : 2^164 ≤ Nat.log 2 n) :
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    L + J / 3 - 4 * Real.logb 2 J - 60 ≤ (f n : ℝ) ∧
      (f n : ℝ) ≤ L + J / 2 + 4 := by
  sorry

/-- The extremal function is asymptotic to the base-two logarithm. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at "<repo url>"]
theorem erdos_963.variants.asymptotic :
    (fun n : ℕ => (f n : ℝ)) ~[atTop] (fun n : ℕ => Real.logb 2 n) := by
  sorry

/-- At every cardinality, the dissociated rank is within three of the floor logarithm. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at "<repo url>"]
theorem erdos_963.variants.within_three (n : ℕ) : Nat.log 2 n ≤ f n + 3 := by
  sorry

```

## PR description

**Title** Add Lean-verified second-order estimates for Erdős problem 963

The variants record a diverging surplus over the base-two logarithm, the second-order bounds, the eventual floor bound with an explicit threshold, and a lower bound within three of the floor logarithm at every cardinality. They use the existing `Erdos963.f` on arbitrary finite real sets. The proof repository proves definitional equality with its internal extremal function and checks the resulting theorem signatures against the vendored upstream definition.

The leading asymptotic is included as a solved variant. The all-positive-integer floor bound in part (ii) and the positive-real variant remain open. The local Lean audit checks the variant proofs using only `propext`, `Classical.choice`, and `Quot.sound`.

Chris Ozols directed the work. GPT-6.3 Astra produced the mathematics and Lean. The lower-bound argument builds on the Erdős #1 cube-root construction credited to GPT-6 Astra in Boris Alexeev’s repository.
