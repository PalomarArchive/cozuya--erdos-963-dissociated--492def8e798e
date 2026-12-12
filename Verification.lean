module

public import Astra963.Sharp
public import Astra963.Three
public import FormalConjectures.ErdosProblems.«963»

@[expose] public section

open Filter Asymptotics

namespace Verification

theorem f_eq : Erdos963.f = Astra963.f := rfl

theorem erdos963_eventually :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n ≤ Erdos963.f n := by
  rw [f_eq]
  filter_upwards [Astra963.erdos963_eventually] with n hn
  apply Astra963.le_f
  intro S hS
  obtain ⟨T, hTS, hcard, hT⟩ := hn S hS
  exact ⟨T, hTS, hcard.ge, hT⟩

theorem erdos963_plus (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n + m ≤ Erdos963.f n := by
  rw [f_eq]
  filter_upwards [Astra963.erdos963_plus m] with n hn
  apply Astra963.le_f
  intro S hS
  obtain ⟨T, hTS, hcard, hT⟩ := hn S hS
  exact ⟨T, hTS, hcard.ge, hT⟩

theorem f_bounds {n : ℕ} (hn : 2^164 ≤ Nat.log 2 n) :
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    L + J / 3 - 4 * Real.logb 2 J - 60 ≤ (Erdos963.f n : ℝ) ∧
      (Erdos963.f n : ℝ) ≤ L + J / 2 + 4 := by
  rw [f_eq]
  exact Astra963.f_bounds hn

theorem erdos963_difference :
    Tendsto (fun n : ℕ => (Erdos963.f n : ℝ) - Real.logb 2 n) atTop atTop := by
  simpa only [f_eq] using Astra963.erdos963_difference

theorem erdos963_second (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.logb 2 n
      let J := Real.logb 2 L
      L + (1 / 3 - ε) * J ≤ (Erdos963.f n : ℝ) ∧
        (Erdos963.f n : ℝ) ≤ L + (1 / 2 + ε) * J := by
  simpa only [f_eq] using Astra963.erdos963_second ε hε

theorem erdos963_asymptotic :
    (fun n : ℕ => (Erdos963.f n : ℝ)) ~[atTop] (fun n : ℕ => Real.logb 2 n) := by
  simpa only [f_eq] using Astra963.erdos963_asymptotic

theorem erdos963_floor {n : ℕ} (hlog : 2^163 + 3 ≤ Nat.log 2 n) :
    Nat.log 2 n ≤ Erdos963.f n := by
  rw [f_eq]
  apply Astra963.le_f
  intro S hS
  have hlevel : Astra963.level (0 + 1) = 2^163 + 3 := by decide
  have hlarge : Astra963.level (0 + 1) ≤ Nat.log 2 S.card + 0 := by
    rw [hlevel, hS, Nat.add_zero]
    exact hlog
  obtain ⟨T, hTS, hcard, hT⟩ := Astra963.large 0 S hlarge
  exact ⟨T, hTS, by simpa [hS] using hcard.ge, hT⟩

theorem erdos963_floor_of_pow {n k : ℕ} (hk : 2^163 + 3 ≤ k)
    (hn : 2^k ≤ n) : Nat.log 2 n ≤ Erdos963.f n :=
  erdos963_floor (hk.trans (Nat.le_log_of_pow_le Nat.one_lt_two hn))

theorem erdos963_three (n : ℕ) : Nat.log 2 n ≤ Erdos963.f n + 3 := by
  simpa only [f_eq] using Astra963.erdos963_three n

end Verification
