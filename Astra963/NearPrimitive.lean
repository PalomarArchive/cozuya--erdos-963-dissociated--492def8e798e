module

public import Astra963.NearArea
public import Mathlib.Algebra.Ring.GeomSum

/-! Exact grid integrals from elementary telescoping inequalities. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset Filter Topology

variable {a b : ℝ} {J : ℕ}

private def idx (x : ℝ) (J : ℕ) := ⌈x*J⌉₊
private def edge (x : ℝ) (J : ℕ) := node J (idx x J)

private lemma grid_cut (hj : 0 < J) (hb : b ≤ 1) (a : ℝ) (f : ℝ → ℝ) :
    grid J (cut a b f) = ∑ i ∈ Ico (idx a J) (idx b J), f (node J i) / (J:ℝ) := by
  have he : (range J).filter (fun j => a ≤ node J j ∧ node J j < b) =
      Ico (idx a J) (idx b J) := by
    have h : b*J ≤ (J:ℝ) := by simpa using mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg J)
    ext j
    rw [mem_filter,mem_range,mem_Ico,node,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),
      idx,idx,Nat.ceil_le,Nat.lt_ceil]
    exact ⟨fun H => H.2,fun H => ⟨by exact_mod_cast H.2.trans_le h,H⟩⟩
  rw [grid_eq]
  unfold cut
  rw [← sum_filter,he]
  simp only [div_eq_mul_inv,sum_mul]

private lemma edge_lim (ha : 0 ≤ a) : Tendsto (edge a) atTop (𝓝 a) := by
  have hu : Tendsto (fun J : ℕ => a+1/(J:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [edge,node,le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [edge,node,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ a*J)).le

private lemma mesh_sandwich (hj : 0 < J) (hab : a ≤ b) (hb : b ≤ 1)
    (f P : ℝ → ℝ) (h : ∀ x y, a ≤ x → x ≤ y →
      f x*(y-x) ≤ P y - P x ∧ P y - P x ≤ f y*(y-x)) :
    P (edge b J) - P (edge a J) - (f (edge b J)-f (edge a J))/J ≤ grid J (cut a b f) ∧
    grid J (cut a b f) ≤ P (edge b J) - P (edge a J) := by
  have hi : idx a J ≤ idx b J := Nat.ceil_mono (by gcongr)
  have he (i) (hi : i ∈ Ico (idx a J) (idx b J)) :
      f (node J i) / J ≤ P (node J (i+1)) - P (node J i) ∧
      P (node J (i+1)) - P (node J i) ≤ f (node J (i+1)) / J := by
    have h₁ : a ≤ node J i := (le_div_iff₀ (by positivity : 0 < (J:ℝ))).mpr
      (Nat.ceil_le.mp (mem_Ico.mp hi).1)
    have he : node J (i+1) - node J i = 1/(J:ℝ) := by
      simp only [node,Nat.cast_add,Nat.cast_one]
      ring
    have h₂ : node J i ≤ node J (i+1) := by
      apply sub_nonneg.mp
      rw [he]
      positivity
    simpa only [he,mul_one_div] using h _ _ h₁ h₂
  have h₁ := sum_le_sum (s:=Ico (idx a J) (idx b J)) fun i hi => (he i hi).1
  have h₂ := sum_le_sum (s:=Ico (idx a J) (idx b J)) fun i hi => (he i hi).2
  have h₃ := sum_Ico_sub (fun j => f (node J j)/J) hi
  have h₄ := sum_Ico_sub (fun j => P (node J j)) hi
  rw [sum_sub_distrib] at h₃
  rw [grid_cut hj hb]
  unfold edge
  rw [sub_div]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem seg_primitive (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {f P : ℝ → ℝ} (hf : ∀ x, a ≤ x → ContinuousAt f x)
    (hp : ∀ x, a ≤ x → ContinuousAt P x)
    (h : ∀ x y, a ≤ x → x ≤ y →
      f x*(y-x) ≤ P y - P x ∧ P y - P x ≤ f y*(y-x)) :
    seg a b f = P b - P a := by
  have ht : Tendsto (fun J => P (edge b J) - P (edge a J)) atTop (𝓝 (P b-P a)) :=
    ((hp b hab).tendsto.comp (edge_lim (ha.trans hab))).sub
      ((hp a le_rfl).tendsto.comp (edge_lim ha))
  have hw : Tendsto (fun J => (f (edge b J)-f (edge a J))/(J:ℝ)) atTop (𝓝 0) :=
    (((hf b hab).tendsto.comp (edge_lim (ha.trans hab))).sub
      ((hf a le_rfl).tendsto.comp (edge_lim ha))).div_atTop tendsto_natCast_atTop_atTop
  have hl := ht.sub hw
  rw [sub_zero] at hl
  apply area_of_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
    ((eventually_gt_atTop 0).mono fun _ hj => (mesh_sandwich hj hab hb f P h).1)
    ((eventually_gt_atTop 0).mono fun _ hj => (mesh_sandwich hj hab hb f P h).2)

lemma seg_pow (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (k : ℕ) :
    seg a b (fun x => x^k) = b^(k+1)/(k+1:ℝ) - a^(k+1)/(k+1:ℝ) := by
  apply seg_primitive ha hab hb (P:=fun x => x^(k+1)/(k+1:ℝ))
    (fun _ _ => (continuous_id.pow _).continuousAt)
    (fun _ _ => ((continuous_id.pow _).div_const _).continuousAt)
  intro x y hx hxy
  have hx' := ha.trans hx
  have hy := hx'.trans hxy
  have h1 (z : ℝ) : (∑ _i ∈ range (k+1), z^k) = (k+1:ℝ)*z^k := by simp
  let g (i : ℕ) := y^i * x^(k+1-1-i)
  have h2 : (k+1:ℝ)*x^k ≤ ∑ i ∈ range (k+1), g i := by
    rw [← h1]
    refine sum_le_sum fun i hi => ?_
    have hh : x^k = x^i*x^(k+1-1-i) := by
      rw [← pow_add,show i+(k+1-1-i) = k by have := mem_range.mp hi; omega]
    rw [hh]
    unfold g
    gcongr
  have h3 : (∑ i ∈ range (k+1), g i) ≤ (k+1:ℝ)*y^k := by
    rw [← h1]
    refine sum_le_sum fun i hi => ?_
    have hh : y^k = y^i*y^(k+1-1-i) := by
      rw [← pow_add,show i+(k+1-1-i) = k by have := mem_range.mp hi; omega]
    rw [hh]
    unfold g
    gcongr
  rw [← sub_div,← geom_sum₂_mul,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · rw [mul_comm _ ((k:ℝ)+1),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hxy)
  rw [mul_comm _ ((k:ℝ)+1),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hxy)

lemma seg_const (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (c : ℝ) :
    seg a b (fun _ => c) = c*(b-a) := by
  simpa using (seg_mul a b c (fun x => x^0)).trans (congrArg (c * ·) (seg_pow ha hab hb 0))

lemma seg_inv_sq (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    seg a b (fun x => 1/x^2) = 1/a - 1/b := by
  have he : seg a b (fun x => -1*(1/x^2)) = 1/b - 1/a := by
    apply seg_primitive ha.le hab hb (P:=fun x => 1/x)
    · intro x hx
      exact continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (ha.trans_le hx).ne'))
    · intro x hx
      exact continuousAt_const.div continuousAt_id (ha.trans_le hx).ne'
    intro x y hx hxy
    have hx' := ha.trans_le hx
    have hy := hx'.trans_le hxy
    constructor <;> field_simp <;> nlinarith [sq_nonneg (y-x)]
  rw [seg_mul] at he
  linarith

end Astra963.Near
