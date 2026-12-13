module

public import Astra963.NearCode

/-! The two roundings preserve every ternary zero relation of a selection
of total cost below one. The low binary digits remove the early lists. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {ι : Type} [Fintype ι]

lemma round_sum {e z : ι → ℤ} {f h : ι → ℝ} (he : ∀ i, |e i| ≤ 1)
    (hf : ∑ i, (e i:ℝ)*f i = 0) (hz : ∀ i, |f i-z i| ≤ h i)
    (hc : ∑ i, h i < 1) : ∑ i, e i*z i = 0 := by
  have hs : |∑ i, (e i:ℝ)*(f i-z i)| < 1 := by
    apply lt_of_le_of_lt _ hc
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast he i)).trans (hz i)
  simp only [mul_sub,sum_sub_distrib,hf,zero_sub,abs_neg] at hs
  have ht : |∑ i, e i*z i| < 1 := by exact_mod_cast hs
  exact of_not_not fun hh => ht.not_ge (Int.one_le_abs hh)

lemma round_twice {e : ι → ℤ} (he : ∀ i, |e i| ≤ 1)
    {p : ι → Point} {H : ι → ℕ} {a : State} {h : ι → ℝ}
    (hx : ∑ i, e i*((p i).1:ℤ) = 0)
    (h₁ : ∀ i, |((p i).1:ℝ)*a.1 - (p i).2.1| ≤ h i)
    (h₂ : ∀ i, |((p i).1:ℝ)*a.2.1 + (p i).2.1*a.2.2 - H i*((p i).2.2:ℝ)| ≤ h i)
    (hc : ∑ i, h i < 1) :
    (∑ i, e i*(p i).2.1) = 0 ∧ (∑ i, e i*((H i:ℤ)*(p i).2.2)) = 0 := by
  have hx' : (∑ i, (e i:ℝ)*((p i).1:ℝ)) = 0 := by exact_mod_cast hx
  have hq : (∑ i, e i*(p i).2.1) = 0 := by
    apply round_sum (f:=fun i => ((p i).1:ℝ)*a.1) he _ h₁ hc
    simp only [← mul_assoc,← sum_mul,hx',zero_mul]
  refine ⟨hq,?_⟩
  have hq' : (∑ i, (e i:ℝ)*((p i).2.1:ℝ)) = 0 := by exact_mod_cast hq
  apply round_sum (f:=fun i => ((p i).1:ℝ)*a.2.1 + (p i).2.1*a.2.2) he _ _ hc
  · simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,hx',hq',zero_mul,zero_add]
  intro i
  simpa only [Int.cast_mul,Int.cast_natCast] using h₂ i

lemma remove_early {d : ℕ} (a e : Fin d → ℤ) (b : ℤ)
    (ha : ∀ i, a i % 2 = 1) (he : ∀ i, |e i| ≤ 1)
    (hz : (∑ i, e i*(2^i.val*a i)) + 2^d*b = 0) : e = 0 ∧ b = 0 := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty, pow_zero,one_mul,zero_add] at hz
    exact ⟨Subsingleton.elim _ _,hz⟩
  | succ d ih =>
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ'] at hz
    have h₁ (i : Fin d) : e i.succ * (2*2^i.val*a i.succ) =
        2*(e i.succ * (2^i.val*a i.succ)) := by ring
    simp_rw [h₁, ← mul_sum] at hz
    rw [mul_assoc (2:ℤ) (2^d) b] at hz
    have h0 : e 0 = 0 := by
      have ho := ha 0
      rcases digit (he 0) with h|h|h <;> rw [h] at hz <;> omega
    obtain ⟨he',hb⟩ := ih (fun i => a i.succ) (fun i => e i.succ)
      (fun _ => ha _) (fun _ => he _) (by
        rw [h0,zero_mul,zero_add] at hz
        rw [← mul_add] at hz
        exact (mul_eq_zero.mp hz).resolve_left (by norm_num))
    refine ⟨?_,hb⟩
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun he' i

lemma reindex {d : ℕ} {S : Finset ℕ} (g : ι ≃ Fin d)
    (p : ι → Point) (hp : ∀ i, (p i).1 ∈ S) (hf : Free (fun i => ((p i).1:ℤ))) :
    Select S d := by
  refine ⟨fun i => (p (g.symm i)).1,fun _ => hp _,?_⟩
  intro e he hr
  have hz := hf (fun i => e (g i)) (fun _ => he _) (by
    rw [← g.sum_comp] at hr
    simpa only [Equiv.symm_apply_apply] using hr)
  funext i
  simpa using congrFun hz (g.symm i)

end Astra963.Near
