module

public import Astra963.NearPool

/-! Quadratic majorants of the cost of an integer count. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

def quad (A B C x : ℝ) := A*(x^2-x) + B*x + C
def poly (A B C m : ℝ) := A*m^2 + B*m + C

variable {o : Kind} {j H : ℕ} {S : Finset ℕ} {h l u D A b c m δ : ℝ}

lemma mean_quad {f : State → ℝ} {g : State → ℝ} (hg : Bd g) (hm : Moments f m δ)
    (ha : 0 ≤ A) (h : ∀ a, g a ≤ quad A b c (f a)) :
    mean g ≤ poly A b c m + (A*m^2)*δ := by
  have hb : Bd (fun a => quad A b c (f a)) :=
    (((Bd.const A).mul (hm.bound.sq.sub hm.bound)).add
      ((Bd.const b).mul hm.bound)).add (Bd.const c)
  apply (mean_mono hg hb h).trans
  simp only [quad,poly,mean_add,mean_sub,mean_mul,mean_const,hm.avg]
  linarith only [mul_le_mul_of_nonneg_left hm.second ha]

lemma poly_nn (ha : 0 < A) (hd : b^2 ≤ 4*A*c) (x : ℝ) : 0 ≤ poly A b c x := by
  unfold poly
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by positivity)
  linarith only [hd,sq_nonneg (2*A*x+b)]

lemma main_quad (hs : Setup j S) (hL : 2 ≤ width o H)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hD : m = target o S.card (width o H)*h^2)
    (ha : 0 ≤ A) (hn : 0 ≤ poly A b c m) (he : A*m^2 ≤ factor o)
    (hq : ∀ z : ℕ, pay o h z ≤ quad A b c z) :
    mainCost o S j H h ≤ poly A b c m := by
  unfold mainCost err
  split
  · linarith only [cost_le o S H h, hn]
  next h' =>
    have hp := (edge2_pos _).trans_le (le_of_not_gt h')
    have hm := count_moments hs hL hp hh'
    rw [← hD] at hm
    have hl := mean_quad (Bd.pay o h (count o S H h)) hm ha (fun a => hq _)
    unfold cost
    linarith only [hl,mul_le_mul_of_nonneg_right he (div_nonneg (eta_pos j).le hh)]

lemma LocalBd.poly (hl : 0 ≤ l) (hu : u ≤ 1) (A b c D : ℝ) :
    LocalBd l u (fun x => Near.poly A b c (D*x^2)) := by
  refine ⟨|A| * D^2 + |b| * |D| + |c|,by positivity,?_⟩
  intro x hx hx'
  have h₁ : 0 ≤ x := hl.trans hx
  have h₂ := hx'.le.trans hu
  have h₃ : x^2 ≤ 1 := pow_le_one₀ h₁ h₂
  have hb : |D*x^2| ≤ |D| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (abs_nonneg _) h₃
  have hd : |(D*x^2)^2| ≤ D^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul b]
  exact add_le_add (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

def integralQ (A b c D l u : ℝ) :=
  A*D^2*(u^5/5-l^5/5) + b*D*(u^3/3-l^3/3) + c*(u-l)

lemma seg_poly (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) (A b c D : ℝ) :
    seg l u (fun x => poly A b c (D*x^2)) = integralQ A b c D l u := by
  have he (x : ℝ) : poly A b c (D*x^2) = A*D^2*x^4 + b*D*x^2 + c := by unfold poly; ring
  simp_rw [he]
  rw [seg_add,seg_add,seg_mul,seg_mul,seg_pow hl hlu hu 4,seg_pow hl hlu hu 2,seg_const hl hlu hu]
  unfold integralQ
  norm_num

theorem segment_bound (hs : Setup j S) (hL : 2 ≤ width o H)
    (hD : target o S.card (width o H) = D) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (ha : 0 < A) (hd : b^2 ≤ 4*A*c) (he : A*(D*u^2)^2 ≤ factor o)
    (hq : ∀ x, l ≤ x → x < u → ∀ z : ℕ, pay o x z ≤ quad A b c z) :
    seg l u (mainCost o S j H) ≤ integralQ A b c D l u := by
  have hD' : 0 < D := by
    rw [← hD]
    have := o.alpha_pos
    have := hs.card_pos
    have : 0 < width o H := by linarith
    unfold target
    positivity
  rw [← seg_poly hl hlu hu]
  apply seg_mono ((Bd.mainCost ..).localize _ _) (LocalBd.poly hl hu ..)
  intro x hx hx'
  have h₁ := hl.trans hx
  exact main_quad hs hL h₁ (hx'.le.trans hu) (by rw [hD]) ha.le (poly_nn ha hd _)
    (le_trans (by gcongr) he) (hq x hx hx')

end Astra963.Near
