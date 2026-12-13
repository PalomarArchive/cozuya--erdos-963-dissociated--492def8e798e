module

public import Astra963.Selection
public import Astra963.Profiles

/-! Balanced modular labels with a cube-root saving. -/

@[expose] public section

open Finset
namespace Astra963

def Good (r K : ℕ) : Prop :=
  ∃ (q : ℕ) (c : Fin r → ℕ), 0 < q ∧ K * q ≤ 2 * 2^r ∧
    (∀ i, c i < q) ∧ BalancedModular q c

open Sweep in
private theorem good_initial (k : ℕ) : Good (0::circuit k).length (k+2) := by
  obtain ⟨q,hq,he,c,hc,hb⟩ := schedule_modulus (circuit_path k)
  refine ⟨q,c,hq,?_,hc,hb⟩
  have h : ((k:ℝ)+2) * q ≤ 2 * (2:ℝ)^(0::circuit k).length := by
    rw [he, mul_left_comm, mul_comm 2 ((2:ℝ)^_)]
    exact mul_le_mul_of_nonneg_left (head_bound k) (by positivity)
  exact_mod_cast h

private theorem good_succ {r K : ℕ} (h : Good r K) : Good (r+1) K := by
  obtain ⟨q,c,hq,hc,hl,hb⟩ := h
  refine ⟨2*q, Fin.cons 1 (fun i => 2*c i), by omega, ?_, ?_, ?_⟩
  · rw [pow_succ]
    nlinarith
  · intro i
    cases i using Fin.cases with
    | zero => simpa using (show 1 < 2*q by omega)
    | succ i => simpa using hl i
  · intro e he hbal hrel
    rw [Fin.sum_univ_succ] at hbal hrel
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      mul_one] at hrel
    have h2 : (∑ i : Fin r, e i.succ * (2 * (c i : ℤ))) =
        2 * ∑ i : Fin r, e i.succ * (c i : ℤ) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [h2] at hrel
    obtain ⟨z,hz⟩ := hrel
    rw [mul_assoc] at hz
    have h0 : e 0 = 0 := by
      have := abs_le.mp (he 0)
      omega
    apply zero_of_tail h0
    exact hb _ (fun i => he i.succ) (by omega) ⟨z, by omega⟩

theorem good_of_cube {K r : ℕ} (hK : 2 ≤ K) (hr : K^3 ≤ r) : Good r K := by
  let k := K - 2
  have hk : k+2 = K := by omega
  have h0 : (0::Sweep.circuit k).length ≤ r := (Sweep.circuit_length k).trans (by rwa [hk])
  clear hr
  induction r, h0 using Nat.le_induction with
  | base => rw [← hk]; exact good_initial k
  | succ r hr ih => exact good_succ ih


/-- A congruence that detects all relations with small imbalance. -/
theorem split_balance {r t q : ℕ} (c : Fin r → ℕ)
    (hc : BalancedModular q c) (e : Fin r → ℤ) (he : ∀ i, |e i| ≤ 1)
    (ht : |∑ i, e i| ≤ (t : ℤ))
    (hd : (((t:ℤ)+1)*q) ∣ ((t:ℤ)+1) * (∑ i, e i * (c i : ℤ)) + ∑ i, e i) :
    e = 0 := by
  obtain ⟨z, hz⟩ := hd
  rw [mul_assoc] at hz
  have hb : (∑ i, e i) = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (t:ℤ)+1)
    · exact ⟨q*z - (∑ i, e i * (c i : ℤ)), by rw [mul_sub]; omega⟩
    · have := abs_le.mp ht
      omega
  rw [hb, add_zero] at hz
  exact hc e he hb ⟨z, mul_left_cancel₀ (by positivity : (t:ℤ)+1 ≠ 0) hz⟩

private theorem coeff_bound {t : ℕ} (e : Fin t → ℤ) (he : ∀ i, |e i| ≤ 1) :
    |∑ i, e i| ≤ (t : ℤ) := by
  simpa using (abs_sum_le_sum_abs e univ).trans
    (sum_le_sum (s := univ) (fun i _ => he i))

theorem separate {t r q : ℕ} (c : Fin r → ℕ) (hc : BalancedModular q c)
    (u : Fin t → ℕ) (v : Fin r → ℕ)
    (hu : ∀ i, ∃ j : ℕ, u i = (t+1)*q*j+0)
    (hv : ∀ i, ∃ j : ℕ, v i = (t+1)*q*j+((t+1)*c i+1))
    (e : Fin t → ℤ) (d : Fin r → ℤ) (he : ∀ i, |e i| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (hbal : (∑ i, e i) + ∑ i, d i = 0)
    (hrel : (∑ i, e i * (u i : ℤ)) + ∑ i, d i * (v i : ℤ) = 0) :
    d = 0 := by
  apply split_balance (t := t) c hc d hd
  · rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hbal), abs_neg]
    exact coeff_bound e he
  choose a ha using hu
  choose b hb using hv
  refine ⟨-((∑ i, e i * (a i : ℤ)) + ∑ i, d i * (b i : ℤ)), ?_⟩
  rw [mul_neg, mul_add, ← sub_eq_zero]
  simp only [ha, hb, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_zero] at hrel
  have hh : ((t:ℤ)+1) * (∑ i, d i * (c i : ℤ)) + (∑ i, d i)
       - -(((t:ℤ)+1)*q * (∑ i, e i * (a i : ℤ)) + ((t:ℤ)+1)*q * (∑ i, d i * (b i : ℤ))) =
       (∑ i, e i * (((t:ℤ)+1)*q * (a i : ℤ))) +
       ∑ i, d i * (((t:ℤ)+1)*q * (b i : ℤ) + (((t:ℤ)+1)*c i+1)) := by
    simp only [Finset.mul_sum, mul_add, mul_one, Finset.sum_add_distrib,
      mul_left_comm, mul_comm]
    ring
  exact hh.trans hrel

end Astra963
