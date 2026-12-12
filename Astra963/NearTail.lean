module

public import Astra963.NearCert

/-! Tail bound for empty first lists and summation of the scaled costs. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {S : Finset ℕ} {j H : ℕ} {m s : ℝ}

lemma empty_tail (hm : 0 < m) (x : ℝ) (z : ℕ) :
    pay .early x z ≤ quad (1/m^2) (1/m^2 - 2/m) 1 z := by
  by_cases hz : z = 0
  · simp [pay,quad,hz]
  simp only [pay,ite_eq_right hz]
  have he : quad (1/m^2) (1/m^2 - 2/m) 1 z = ((z:ℝ)-m)^2/m^2 := by
    unfold quad
    field_simp
    ring
  rw [he]
  positivity

lemma tail_integral (hs : Setup j S) (hL : 2 ≤ width .early H)
    (hD : target .early S.card (width .early H) = s^2) (hs' : 4 ≤ s) :
    seg (4/s) 1 (mainCost .early S j H) ≤ 1/s^2*(1/(4/s)-1/1) := by
  have hp : 0 < s := by linarith
  have hl : 0 < 4/s := by positivity
  have hu := (div_le_one hp).mpr hs'
  have hb : LocalBd (4/s) 1 (fun x => 1/s^2 * (1/x^2)) := by
    refine ⟨1/s^2 * (1/(4/s)^2), by positivity, ?_⟩
    intro x hx _
    rw [abs_of_nonneg (by positivity)]
    dsimp
    gcongr
  rw [← seg_inv_sq hl hu le_rfl,← seg_mul]
  apply seg_mono ((Bd.mainCost ..).localize _ _) hb
  intro x hx hx'
  have hx'₀ := hl.trans_le hx
  let m := s^2*x^2
  have hm : 0 < m := by unfold m; positivity
  have he : poly (1/m^2) (1/m^2 - 2/m) 1 m = 1/s^2 * (1/x^2) := by
    have he : poly (1/m^2) (1/m^2 - 2/m) 1 m = 1/m := by
      unfold poly
      field_simp
      ring
    rw [he]
    exact (one_div_mul_one_div _ _).symm
  rw [← he]
  apply main_quad hs hL (hx'₀.le) hx'.le (by rw [hD]) (by positivity) _ _ (empty_tail hm x)
  · rw [he]; positivity
  simp [factor,hm.ne']

theorem early_integral (hs : Setup j S) (hL : 2 ≤ width .early H)
    (hD : target .early S.card (width .early H) = s^2) (hs' : 4 ≤ s) :
    area (mainCost .early S j H) ≤ (1542/1000)/s - 1/s^2 := by
  have hp : 0 < s := by linarith
  rw [← seg_full,← seg_join (show 0 ≤ 4/s by positivity) ((div_le_one hp).mpr hs')]
  apply (add_le_add (first_integral hs hL hD hs') (tail_integral hs hL hD hs')).trans
  apply le_of_eq
  field_simp
  ring

def scale (i : ℕ) : ℝ := √(128*(898/1000)*2^i)
def bank (i : ℕ) := (5266/1000)/scale i - 2/(scale i)^2

lemma scale_sq (i) : scale i ^ 2 = 128*(898/1000)*2^i := Real.sq_sqrt (by positivity)

lemma scale_low (i) : 1072/100 ≤ scale i := by
  have hs : 0 ≤ scale i := Real.sqrt_nonneg _
  nlinarith [scale_sq i,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)]

lemma scale_hi (i) : 4 ≤ scale i := by linarith [scale_low i]

lemma scale_pos (i) : 0 < scale i := by linarith [scale_hi i]

lemma bank_nn (i) : 0 ≤ bank i := by
  have := scale_pos i
  unfold bank
  field_simp
  linarith [scale_hi i]

lemma bank_step (i) :
    (1542/1000)/scale i - 1/scale i^2 ≤ bank i - bank (i+1) := by
  have hp := scale_pos i
  have he : scale (i+1) = scale i * √2 := by
    unfold scale
    rw [pow_succ,← mul_assoc,Real.sqrt_mul (by positivity)]
  have he' : scale (i+1)^2 = scale i^2*2 := by rw [he,mul_pow,Real.sq_sqrt (by norm_num)]
  have h' : (5266/1000)/scale (i+1) ≤ ((5266:ℝ)/1000-1542/1000)/scale i := by
    rw [he]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  unfold bank
  rw [he']
  rw [show (2:ℝ)/(scale i^2*2) = 1/scale i^2 by ring]
  linear_combination h'

lemma bank_start : bank 0 ≤ 474/1000 := by
  have hh := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (5266:ℝ)/1000)
    (by norm_num : (0:ℝ) < 1072/100) (scale_low 0)
  rw [bank,scale_sq]
  linarith

lemma early_width (i : ℕ) : 2 ≤ width .early (2^i) := by
  simp only [width,Kind.step,Nat.cast_pow,Nat.cast_ofNat]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)]

lemma early_target (hs : Setup j S) {i} (hi : i ∈ range (40+j)) :
    target .early S.card (width .early (2^i)) = scale (40+j-1-i)^2 := by
  have he : (2:ℝ)^(42+j) = 2^(40+j-1-i)*2^i*2^3 := by
    rw [← pow_add,← pow_add,show 40+j-1-i+i+3=42+j by have := mem_range.mp hi; omega]
  rw [target,hs.size_real,he,scale_sq]
  simp only [Kind.alpha,width,Kind.step,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem early_total (hs : Setup j S) :
    (∑ i ∈ range (40+j), area (mainCost .early S j (2^i))) ≤ 474/1000 := by
  have hh := sum_range_reflect (fun i => bank i - bank (i+1)) (40+j)
  rw [sum_range_sub'] at hh
  apply le_trans _ ((le_of_eq hh).trans ((sub_le_self _ (bank_nn _)).trans bank_start))
  exact sum_le_sum fun i hi => (early_integral hs (early_width i)
    (early_target hs hi) (scale_hi _)).trans (bank_step _)

theorem last_total (hs : Setup j S) :
    area (mainCost .last S j (2^(40+j))) ≤ 517/1000 := by
  apply last_integral hs
  · simp only [width,Kind.step,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,mul_one]
    exact le_self_pow₀ (by norm_num) (by omega)
  rw [target,hs.size_real,show 42+j=40+j+2 by omega,pow_add]
  simp only [lastD,Kind.alpha,width,Kind.step,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

end Astra963.Near
