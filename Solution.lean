module

public import Verification

/-!
# Erdős problem 963: solution

Proofs of the declarations stated in `Challenge.lean`. `Erdos963.f` here is the definition in the
pinned Formal Conjectures problem file, which `Challenge.lean` copies. Each theorem is the
corresponding result of `Verification.lean`, whose proofs are in `Astra963`.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos963

/-- The surplus of $f(n)$ over $\log_2 n$ tends to infinity. -/
theorem erdos963_difference :
    Tendsto (fun n : ℕ => (f n : ℝ) - Real.logb 2 n) atTop atTop :=
  Verification.erdos963_difference

/-- With $L=\log_2 n$ and $J=\log_2 L$, for every $\varepsilon>0$ and all sufficiently large $n$,
$L+(1/3-\varepsilon)J\leq f(n)\leq L+(1/2+\varepsilon)J$. -/
theorem erdos963_second (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.logb 2 n
      let J := Real.logb 2 L
      L + (1 / 3 - ε) * J ≤ (f n : ℝ) ∧
        (f n : ℝ) ≤ L + (1 / 2 + ε) * J :=
  Verification.erdos963_second ε hε

/-- With $L=\log_2 n$ and $J=\log_2 L$, if $\lfloor\log_2 n\rfloor\geq 2^{164}$ then
$L+J/3-4\log_2 J-60\leq f(n)\leq L+J/2+4$. -/
theorem f_bounds {n : ℕ} (hn : 2^164 ≤ Nat.log 2 n) :
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    L + J / 3 - 4 * Real.logb 2 J - 60 ≤ (f n : ℝ) ∧
      (f n : ℝ) ≤ L + J / 2 + 4 :=
  Verification.f_bounds hn

/-- For every fixed $m$, the bound $f(n)\geq \lfloor\log_2 n\rfloor + m$ holds for all
sufficiently large $n$. -/
theorem erdos963_plus (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n + m ≤ f n :=
  Verification.erdos963_plus m

/-- The bound $f(n)\geq \lfloor\log_2 n\rfloor$ holds whenever
$\lfloor\log_2 n\rfloor\geq 2^{163}+3$, that is, for every $n\geq 2^{2^{163}+3}$. -/
theorem erdos963_floor {n : ℕ} (hlog : 2^163 + 3 ≤ Nat.log 2 n) :
    Nat.log 2 n ≤ f n :=
  Verification.erdos963_floor hlog

/-- For every $n$, $f(n)\geq \lfloor\log_2 n\rfloor - 3$. -/
theorem erdos963_three (n : ℕ) : Nat.log 2 n ≤ f n + 3 :=
  Verification.erdos963_three n

/-- $f(n)\sim\log_2 n$. This leading asymptotic was already implied by earlier results; it is
stated here because it answers the first part of the problem as Formal Conjectures poses it. -/
theorem erdos963_asymptotic :
    (fun n : ℕ => (f n : ℝ)) ~[atTop] (fun n : ℕ => Real.logb 2 n) :=
  Verification.erdos963_asymptotic

end Erdos963
