module

public import Astra963.Recurrence
public import Astra963.Estimate

/-!
Inequalities for the extremal function after an arbitrary finite number
of iterations, and after the first two iterations with explicit constants.
-/

@[expose] public section

namespace Astra963
open Rec

theorem erdos963_recursive (n d : ℕ) :
    let h := f n + 1
    2^saving d h * n ≤ 2 * overhead d h * 2^h := by
  let h := f n + 1
  obtain ⟨C,hC,he⟩ := capacity d h
  have hc : n < 2*C := by
    by_contra! hn
    have hf : h ≤ f n := by
      apply le_f
      intro S hS
      obtain ⟨g,A,hA,hp,hg⟩ := nat_model S
      have hm : C ≤ A.card := by omega
      obtain ⟨T,ht,hc,hd⟩ := pull_back g hg (hC.strong A hp hm)
      exact ⟨T,ht,hc.ge,hd⟩
    exact (Nat.lt_succ_self _).not_ge hf
  apply le_trans (Nat.mul_le_mul_left _ hc.le)
  rw [mul_left_comm, mul_assoc 2]
  exact Nat.mul_le_mul_left 2 he

private theorem log_est (n d A : ℕ) (hn : n ≠ 0)
    (hc : overhead d (f n + 1) ≤ 2^A) :
    Nat.log 2 n + saving d (f n + 1) ≤ f n + 2 + A := by
  let h := f n + 1
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = 2^saving d h * 2^Nat.log 2 n := by rw [pow_add,mul_comm]
    _ ≤ 2^saving d h * n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn)
    _ ≤ 2 * overhead d h * 2^h := erdos963_recursive n d
    _ ≤ 2^1 * 2^A * 2^h := by gcongr; decide
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; unfold h; omega

private theorem log_scale {n : ℕ} (h : 256 ≤ Nat.log 2 n) :
    let j := Nat.log 2 (Nat.log 2 n)
    let k := tier (f n + 1)
    n ≠ 0 ∧ 8 ≤ j ∧ k+1 ≤ j ∧ j ≤ 3*k+3 := by
  have hn : 2 ≤ n := by
    by_contra! hz
    interval_cases n <;> norm_num at h
  have hn' : n ≠ 0 := by omega
  let l := Nat.log 2 n
  let j := Nat.log 2 l
  have ha : 8 ≤ j := (Nat.le_log_iff_pow_le (by decide) (by unfold l; omega)).mpr h
  have hh : l ≤ f n + 2 + 76 := by
    simpa [saving] using log_est n 0 76 hn' (by simp [overhead])
  have hf : 2*f n ≤ 2*l+j+8 := f_upper hn
  have hj : j < l := Nat.log_lt_self 2 (by unfold l; omega)
  have hm : f n+1 ≤ l*2 := by unfold l at *; omega
  have hu : l ≤ (f n+1)*2 := by unfold l at *; omega
  have hu' := Nat.log_mono_right (b:=2) hu
  have hm' := Nat.log_mono_right (b:=2) hm
  rw [Nat.log_mul_base (by decide : 1 < 2) (by omega)] at hu'
  rw [Nat.log_mul_base (by decide : 1 < 2) (by omega)] at hm'
  refine ⟨hn',ha,?_,?_⟩ <;> unfold tier <;> unfold j at * <;> unfold l at * <;> omega

private theorem first_cost (h j : ℕ) (hj : tier h+1 ≤ j) :
    overhead 1 h ≤ 2^(97+Nat.log 2 j) := by
  have hx : tier h+1 ≤ 2^(Nat.log 2 j+1) :=
    hj.trans (Nat.lt_pow_succ_log_self (by decide) _).le
  have hc : overhead 1 h = 2^20*(tier h+1)*2^76 := by simp [overhead]
  rw [hc]
  apply (Nat.mul_le_mul_right (2^76) (Nat.mul_le_mul_left (2^20) hx)).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem second_scale (h j : ℕ) (hj : 8 ≤ j)
    (hl : tier h + 1 ≤ j) (hu : j ≤ 3*tier h + 3) :
    let a := Nat.log 2 j
    let u := tier (tail h)
    a ≤ 3*u+2 ∧ u+1 ≤ 2*a := by
  have hl' : j ≤ tail h := by unfold tail; omega
  have hu' : tail h ≤ j*2^6 := by unfold tail; omega
  have hl'' := Nat.log_mono_right (b:=2) hl'
  have hu'' : Nat.log 2 (tail h) < Nat.log 2 j + 1 + 6 := by
    apply (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr
    rw [pow_add]
    exact hu'.trans_lt (Nat.mul_lt_mul_of_pos_right
      (Nat.lt_pow_succ_log_self (by decide) _) (by positivity))
  have ha : 3 ≤ Nat.log 2 j := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hj
  unfold tier
  omega

private theorem second_cost (h j : ℕ) (hk : 7 ≤ tier h)
    (hl : tier h + 1 ≤ j) (hu : tier (tail h)+1 ≤ 2*Nat.log 2 j) :
    overhead 2 h ≤ 2^(119+Nat.log 2 j+Nat.log 2 (Nat.log 2 j)) := by
  have hx : tier h+1 ≤ 2^(Nat.log 2 j+1) :=
    hl.trans (Nat.lt_pow_succ_log_self (by decide) _).le
  have hy : tier (tail h)+1 ≤ 2^1*2^(Nat.log 2 (Nat.log 2 j)+1) :=
    hu.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) _).le)
  have hc : overhead 2 h = 2^20*(tier h+1)*(2^20*(tier (tail h)+1)*2^76) := by
    simp [overhead,not_lt.mpr hk]
  rw [hc]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left (2^20) hx)
    (Nat.mul_le_mul_right (2^76) (Nat.mul_le_mul_left (2^20) hy))).trans
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


theorem f_iterated_nat {n : ℕ} (h : 256 ≤ Nat.log 2 n) :
    let l := Nat.log 2 n
    let j := Nat.log 2 l
    let a := Nat.log 2 j
    3*l + j ≤ 3*f n + 3*a + 300 ∧
    3*l + j ≤ 3*f n + 2*a + 3*Nat.log 2 a + 368 := by
  let j := Nat.log 2 (Nat.log 2 n)
  let m := f n + 1
  obtain ⟨hn,hj,hl,hu⟩ := log_scale h
  have h₁ := log_est n 1 _ hn (first_cost m j hl)
  rw [show saving 1 (f n+1) = tier (f n+1) by simp [saving]] at h₁
  unfold j at h₁
  dsimp only
  refine ⟨by omega,?_⟩
  by_cases hk : tier (f n+1) < 7
  · have h₀ := log_est n 0 76 hn (by simp [overhead])
    rw [saving] at h₀
    omega
  obtain ⟨h₂,h₃⟩ := second_scale (f n+1) j hj hl hu
  have h₄ := log_est n 2 _ hn (second_cost (f n+1) j (not_lt.mp hk) hl h₃)
  rw [show saving 2 (f n+1) = tier (f n+1) + tier (tail (f n+1)) by simp [saving,hk]] at h₄
  unfold j at h₂ h₄
  omega

/-- Two lower estimates for the second-order term, with explicit logarithmic
errors and an explicit range. -/
theorem f_iterated {n : ℕ} (h : 256 ≤ Nat.log 2 n) :
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    let K := Real.logb 2 J
    L + J/3 - K - 102 ≤ (f n:ℝ) ∧
    L + J/3 - 2*K/3 - Real.logb 2 K - 125 ≤ (f n:ℝ) := by
  let l := Nat.log 2 n
  let j := Nat.log 2 l
  let a := Nat.log 2 j
  let L := Real.logb 2 n
  let J := Real.logb 2 L
  let K := Real.logb 2 J
  have hl : (l:ℝ) ≤ L ∧ L < (l:ℝ) + 1 := log_int_bounds n
  have hj : (j:ℝ) ≤ Real.logb 2 l ∧ Real.logb 2 l < (j:ℝ) + 1 := log_int_bounds l
  have h₁ : 2 ≤ l := by unfold l; omega
  have h₂ : 8 ≤ j := (log_scale h).2.1
  have h₃ : 3 ≤ a := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h₂
  have hl' : 2 ≤ (l:ℝ) := by exact_mod_cast h₁
  have hj' : (j:ℝ) ≤ J :=
    hj.1.trans (Real.logb_le_logb_of_le (by norm_num) (by linarith) hl.1)
  have hj'' : J ≤ (j:ℝ) + 2 := by
    have hm : L ≤ 2 * (l:ℝ) := by linarith
    have hJ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by linarith : 0 < L) hm
    have he : Real.logb 2 2 = 1 := by
      exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    rw [Real.logb_mul (by norm_num) (by linarith), he] at hJ
    unfold J
    linarith
  have ha : (a:ℝ) ≤ K := (log_int_bounds j).1.trans
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) hj')
  have hb : (Nat.log 2 a:ℝ) ≤ Real.logb 2 K := (log_int_bounds a).1.trans
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) ha)
  have h₄ : 3*(l:ℝ)+j ≤ 3*(f n:ℝ) + 3*a + 300 := by exact_mod_cast (f_iterated_nat h).1
  have h₅ : 3*(l:ℝ)+j ≤ 3*(f n:ℝ) + 2*a + 3*(Nat.log 2 a:ℝ) + 368 := by
    exact_mod_cast (f_iterated_nat h).2
  change L + J/3 - K - 102 ≤ (f n:ℝ) ∧ L + J/3 - 2*K/3 - Real.logb 2 K - 125 ≤ (f n:ℝ)
  constructor <;> linarith only [hl.2,hj'',ha,hb,h₄,h₅]

end Astra963

#print axioms Astra963.sample_lists
#print axioms Astra963.erdos963_recursive
#print axioms Astra963.f_iterated

