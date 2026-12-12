module

public import Astra963.NearPrimitive
public import Astra963.NearVariance

/-! The variance error is capped on a short initial interval. On each
successive dyadic interval its area is bounded by η. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

def eta (j : ℕ) := (3/4:ℝ)^j / 131072
def edge2 (k : ℕ) := 1/(2:ℝ)^k
def err (j : ℕ) (x : ℝ) := if x < edge2 (17+j) then 1 else eta j / x

lemma edge2_pos (k) : 0 < edge2 k := by unfold edge2; positivity

lemma edge2_succ (k) : edge2 k = 2*edge2 (k+1) := by
  simp only [edge2,pow_succ]
  ring

lemma edge2_le (k) : edge2 k ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

lemma eta_pos (j) : 0 < eta j := by unfold eta; positivity

lemma eta_succ (j) : eta (j+1) = eta j * (3/4) := by unfold eta; rw [pow_succ]; ring

lemma eta_lower (j : ℕ) : edge2 (17+j) ≤ eta j := by
  induction j with
  | zero => norm_num [edge2,eta]
  | succ j ih =>
    rw [eta_succ]
    have h := edge2_succ (17+j)
    rw [Nat.add_succ]
    linarith [eta_pos j]

lemma err_nn (j x) : 0 ≤ err j x := by
  unfold err
  split
  · norm_num
  next hx => exact div_nonneg (eta_pos _).le ((edge2_pos _).le.trans (le_of_not_gt hx))

lemma Bd.err (j) : Bd (Near.err j) := by
  refine Bd.of_bounds (b:=eta j / edge2 (17+j)) (err_nn j) ?_
  intro x
  unfold Near.err
  split
  · exact (one_le_div (edge2_pos _)).mpr (eta_lower j)
  next hx => exact div_le_div_of_nonneg_left (eta_pos _).le (edge2_pos _) (le_of_not_gt hx)

private lemma dyadic_sum (j k : ℕ) (hk : k ≤ 17+j) :
    seg (edge2 k) 1 (err j) ≤ k*eta j := by
  induction k with
  | zero =>
    have h : edge2 0 = 1 := by norm_num [edge2]
    rw [h,seg]
    have he : cut 1 1 (err j) = 0 := by
      funext x
      simp [cut]
    simp [he]
  | succ k ih =>
    have h₁ : edge2 (17+j) ≤ edge2 (k+1) := by
      apply one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^(k+1))
      exact pow_le_pow_right₀ (by norm_num) hk
    have h₂ : edge2 (k+1) ≤ edge2 k := by
      rw [edge2_succ k]
      linarith [edge2_pos (k+1)]
    have hb : seg (edge2 (k+1)) (edge2 k) (err j) ≤ eta j := by
      apply (seg_mono ((Bd.err j).localize _ _)
        ((Bd.const (eta j / edge2 (k+1))).localize _ _) ?_).trans
      · rw [seg_const (edge2_pos _).le h₂ (edge2_le k),edge2_succ k,
          show 2*edge2 (k+1) - edge2 (k+1) = edge2 (k+1) by ring,
          div_mul_cancel₀ _ (edge2_pos _).ne']
      intro x hx _
      rw [err,ite_eq_right (not_lt.mpr (h₁.trans hx))]
      exact div_le_div_of_nonneg_left (eta_pos _).le (edge2_pos _) hx
    rw [← seg_join h₂ (edge2_le k)]
    push_cast
    linarith [ih (by omega)]

theorem area_err (j : ℕ) : area (err j) ≤ (18+j:ℝ)*eta j := by
  have h : seg 0 (edge2 (17+j)) (err j) = edge2 (17+j) := by
    rw [seg_congr (g:=fun _ => 1) (fun x _ hx => by rw [err,ite_eq_left hx]),
      seg_const le_rfl (edge2_pos _).le (edge2_le _)]
    ring
  rw [← seg_full, ← seg_join (edge2_pos (17+j)).le (edge2_le _),h]
  have ht := dyadic_sum j (17+j) le_rfl
  push_cast at ht
  linarith [eta_lower j]

theorem err_total (j : ℕ) : (44+j:ℝ)*area (err j) < 7/1000 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (area_err j) (by positivity))
  induction j with
  | zero => norm_num [eta]
  | succ j ih =>
    rw [eta_succ]
    push_cast
    apply lt_of_le_of_lt _ ih
    have he : (44+((j:ℝ)+1)) * (18+(j+1)) * (3/4) ≤ (44+j)*(18+j) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    linarith only [mul_le_mul_of_nonneg_right he (eta_pos j).le]

theorem eta_bound {R : ℝ} (j : ℕ) (hR : 0 < R)
    (hn : (8:ℝ)*2^(42+j) = R^2) : 41/R ≤ eta j := by
  have h : (41:ℝ)^2 ≤ eta j^2 * (8*2^(42+j)) := by
    clear hn hR
    induction j with
    | zero => norm_num [eta]
    | succ j ih =>
      rw [eta_succ,Nat.add_succ,pow_succ (2:ℝ)]
      linarith only [ih]
  rw [hn,← mul_pow] at h
  rw [div_le_iff₀ hR]
  nlinarith [mul_pos (eta_pos j) hR]

end Astra963.Near
