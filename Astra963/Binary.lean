module

public import Astra963.Certificates

/-! Starting the recursion by distinct 2-adic valuations. -/

@[expose] public section

namespace Astra963
open Finset

private theorem binary_unique (h : ℕ) (a : Fin h → ℕ) (e : Fin h → ℤ)
    (he : ∀ i, |e i| ≤ 1)
    (hrel : ∑ i, e i * ((2^(i.val+1)*a i + 2^i.val:ℕ):ℤ) = 0) : e = 0 := by
  induction h with
  | zero => exact Subsingleton.elim _ _
  | succ h ih =>
    rw [Fin.sum_univ_succ] at hrel
    let u := ∑ i : Fin h, e i.succ * ((2^(i.val+1)*a i.succ + 2^i.val:ℕ):ℤ)
    have hx : (∑ i : Fin h, e i.succ *
          ((2^(i.succ.val+1)*a i.succ+2^i.succ.val:ℕ):ℤ)) = 2*u := by
      unfold u
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [Fin.val_succ, pow_succ]
      push_cast
      ring
    rw [hx] at hrel
    simp only [Fin.val_zero, zero_add, pow_one, pow_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hrel
    have h₀ : e 0 = 0 := by
      have h₁ := abs_le.mp (he 0)
      rcases show e 0 = -1 ∨ e 0 = 0 ∨ e 0 = 1 by omega with h|h|h
      · rw [h,neg_one_mul] at hrel; omega
      · exact h
      · rw [h,one_mul] at hrel; omega
    rw [h₀,zero_mul] at hrel
    exact zero_of_tail h₀ (ih (fun i => a i.succ) (fun i => e i.succ)
      (fun i => he i.succ) (show u = 0 by omega))

private def slack (j : ℕ) : ℕ := 2^(5+j/12)

private theorem slack_sum (h : ℕ) : (∑ i : Fin h, 1/(slack i.rev.val:ℝ)) < 1 := by
  let F := fun j : ℕ => (24-(j%12:ℕ):ℝ) / (slack j:ℝ)
  have hf : ∀ j, 1/(slack j:ℝ) = F j - F (j+1) := by
    intro j
    unfold F slack
    by_cases ht : j%12 = 11
    · rw [ht,show (j+1)%12 = 0 by omega,show 5+(j+1)/12 = (5+j/12)+1 by omega, pow_succ]
      push_cast
      ring
    · rw [show (j+1)%12 = j%12+1 by omega,show (j+1)/12 = j/12 by omega]
      push_cast
      ring
  have hp : 0 ≤ F h := by
    have ht : (↑(h%12):ℝ) ≤ 24 := by exact_mod_cast (show h%12 ≤ 24 by omega)
    exact div_nonneg (by linarith) (by positivity)
  have hs : (∑ i : Fin h, 1/(slack i.rev.val:ℝ)) = ∑ j ∈ range h, 1/(slack j:ℝ) :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin h => 1/(slack i.val:ℝ))).trans
      (Fin.sum_univ_eq_sum_range (fun j => 1/(slack j:ℝ)) h)
  rw [hs]
  simp only [hf, sum_range_sub']
  exact lt_of_le_of_lt (sub_le_self _ hp) (show F 0 < 1 by norm_num [F,slack])

theorem capacity_binary (h : ℕ) : Capacity h (2^76*2^h) := by
  intro A hA S hpos hS
  refine ⟨Fin h,inferInstance,Fintype.card_fin _,fun _ => S,fun i => slack i.rev.val,
    fun i => 2^(i.val+1),fun i => 2^i.val,fun _ => Subset.rfl,?_,?_,?_,slack_sum h,?_⟩
  · intro i
    unfold slack
    exact pow_pos (by decide) _
  · intro i
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  · intro i
    apply le_trans _ hS
    apply Nat.mul_le_mul_left
    change 2^16 * 2^(i.val+1) * (2^(5+i.rev.val/12))^12 ≤ 2^76*2^h
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Fin.val_rev]
    omega
  · intro x hx a e he _ hrel
    exact binary_unique h a e he hrel

end Astra963
