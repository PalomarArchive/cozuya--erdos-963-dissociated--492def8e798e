module

public import Astra963.NearAffine
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-! Counting ternary representations of large coefficient sum.
Instead of convolution we weight a digit e by 5^(e+1), and count both signs. -/

@[expose] public section

namespace Astra963.Near
open Finset

abbrev Word (d : ℕ) := Fin d → Fin 3

def toZ (v : Fin 3) : ℤ := (v.val:ℤ) - 1

private def up (v : Fin 3) : ℕ := v.val
private def down (v : Fin 3) : ℕ := 2 - v.val

variable {d : ℕ}

def heavy (d : ℕ) := univ.filter (fun w : Word d => 31 ≤ |∑ i, toZ (w i)|)

private lemma weight (u : Fin 3 → ℕ) (h : ∑ j, 5^(u j) = (31:ℕ)) :
    (∑ w : Word d, ∏ i, (5:ℕ)^(u (w i))) = 31^d := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Fin 3) (fun _ j => (5:ℕ)^(u j))]
  simp [h]

private lemma cost {w : Word d} (hw : w ∈ heavy d) :
    (5:ℕ)^(d+31) ≤ (∏ i, (5:ℕ)^up (w i)) + ∏ i, (5:ℕ)^down (w i) := by
  rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  have h1 : ((∑ i, up (w i) : ℕ) : ℤ) = ∑ i, toZ (w i) + (d:ℤ) := by
    simp [up,toZ,sum_sub_distrib]
  have h2 : ((∑ i, down (w i) : ℕ) : ℤ) = (d:ℤ) - ∑ i, toZ (w i) := by
    have h (i : Fin d) : (down (w i) : ℤ) = 1 - toZ (w i) := by
      unfold down toZ
      omega
    simp [Nat.cast_sum, h, sum_sub_distrib]
  have ha := (mem_filter.mp hw).2
  by_cases hz : 0 ≤ ∑ i, toZ (w i)
  · rw [abs_of_nonneg hz] at ha
    exact le_add_right (Nat.pow_le_pow_right (by decide) (by omega))
  rw [abs_of_neg (lt_of_not_ge hz)] at ha
  exact le_add_left (Nat.pow_le_pow_right (by decide) (by omega))

lemma few_heavy (hlo : 31 ≤ d) (hhi : d ≤ 41) :
    (heavy d).card ≤ 2^(d-4) := by
  have hn : 31^d + 31^d ≤ 2^(d-4) * 5^(d+31) := by
    interval_cases d <;> decide
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5^(d+31) by positivity)
  calc
    _ = ∑ _w ∈ heavy d, (5:ℕ)^(d+31) := by simp
    _ ≤ ∑ w ∈ heavy d, ((∏ i, (5:ℕ)^up (w i)) + ∏ i, (5:ℕ)^down (w i)) :=
      sum_le_sum (fun _ h => cost h)
    _ ≤ ∑ w : Word d, ((∏ i, (5:ℕ)^up (w i)) + ∏ i, (5:ℕ)^down (w i)) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = 31^d + 31^d := by
      rw [sum_add_distrib, weight up (by decide), weight down (by decide)]
    _ ≤ _ := hn

lemma charge_bound (hlo : 31 ≤ d) (hhi : d ≤ 41) (a : Fin d → ℤ)
    (U : Finset ℤ)
    (hu : ∀ x ∈ U, ∃ e : Fin d → ℤ, (∀ i, |e i| ≤ 1) ∧
        31 ≤ |∑ i, e i| ∧ ∑ i, e i * a i = x) :
    U.card ≤ 2^(d-4) := by
  have hsub : U ⊆ (heavy d).image (fun w => ∑ i, toZ (w i) * a i) := by
    intro x hx
    obtain ⟨e,he,hz,hh⟩ := hu x hx
    let w : Word d := fun i => ⟨(e i + 1).toNat, by have := abs_le.mp (he i); omega⟩
    have hw (i : Fin d) : toZ (w i) = e i := by
      simp only [toZ,w]
      have := abs_le.mp (he i)
      omega
    exact mem_image.mpr ⟨w,by simpa [heavy, hw] using hz,by simpa [hw] using hh⟩
  exact (card_le_card hsub).trans (card_image_le.trans (few_heavy hlo hhi))

end Astra963.Near
