module

public import Astra963.NearExpected

/-! Conditional and total variance. The phase radius is chosen once per
list so that its mean count has the specified quadratic coefficient. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {S : Finset ℕ} {x : ℕ} {h L r R : ℝ}

private lemma av_diag (o S) (hL : 0 < L) (hx : 0 < x) (hr : 0 ≤ r) (hu : 2*r ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1) :
    av (fun u => cov (row o S L r h x u) (row o S L r h x u)) ≤
      av (fun u => av (row o S L r h x u)) := by
  let f := row o S L r h x
  have hb (u t) : |f u t| ≤ 2 := by
    rw [abs_of_nonneg (row_nn ..)]
    exact row_bound o S L x u t hr hu hh hh'
  have hb' : Bd (fun u => av (f u)) := Bd.av hb
  have h₀ : Bd (fun u => av (fun t => f u t * f u t)) :=
    Bd.av (B:=2*2) fun u t => by
      rw [abs_mul]
      exact mul_le_mul (hb u t) (hb u t) (abs_nonneg _) (by norm_num)
  exact av_mono (h₀.sub (hb'.mul hb')) hb' (fun u => row_diag o S u hL hx hr hu)

lemma conditional_variance (o) (hs : ∀ x ∈ S, 0 < x) (hL : 0 < L)
    (hr : 0 ≤ r) (hu : 2*r ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hR : 0 < R) (hn : (S.card:ℝ) ≤ R^2) :
    av (fun u => var (fun t => Z o S L r h (u,t))) ≤
      mean (Z o S L r h) + 24*(2*r)^2*h*S.card*R := by
  let f (x : ℕ) := row o S L r h x
  let a (x : ℕ) := av (fun u => av (f x u))
  let C := 6*(2*r)^2*h
  have h₁ (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      av (fun u => cov (f x u) (f y u)) ≤ (if y=x then a x else 0) + C*link x y := by
    by_cases he : y=x
    · subst y
      rw [ite_eq_left rfl]
      exact (av_diag o S hL (hs _ hx) hr hu hh hh').trans
        (le_add_of_nonneg_right (mul_nonneg (by unfold C; positivity) (link_nn ..)))
    rw [ite_eq_right he,zero_add]
    exact av_row_pair o (hs _ hx) (hs _ hy) hx hy (Ne.symm he) hL hr hu hh hh'
  have h₂ : mean (Z o S L r h) = ∑ x ∈ S, a x := by simp only [mean,Z,av_sum,a,f]
  have h₃ (u : ℝ) : var (fun t => Z o S L r h (u,t)) =
      ∑ x ∈ S, ∑ y ∈ S, cov (f x u) (f y u) := var_sum S (fun x => f x u)
  simp_rw [h₃,av_sum]
  apply (sum_le_sum fun x hx => sum_le_sum (h₁ x hx)).trans
  simp only [sum_add_distrib,sum_ite_eq',← mul_sum]
  rw [h₂,show (∑ x ∈ S, if x ∈ S then a x else 0) = ∑ x ∈ S, a x by
    exact sum_congr rfl (fun x hx => ite_eq_left hx)]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (sum_link hs hR hn) (show 0 ≤ C by unfold C; positivity)).trans
  exact le_of_eq (by unfold C; ring)

theorem second_Z (o) (hs : ∀ x ∈ S, 0 < x) (hL : 0 < L)
    (hr : 0 ≤ r) (hu : 2*r ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hR : 0 < R) (hn : (S.card:ℝ) ≤ R^2) :
    mean (fun a => Z o S L r h a ^ 2) - mean (Z o S L r h)^2 ≤
      mean (Z o S L r h) + 96*(2*r)^2*h*S.card*R := by
  have ht := conditional_variance o hs hL hr hu hh hh' hR hn
  have hv : var (fun u => av (fun t => Z o S L r h (u,t))) ≤
      (2*r)^2 * (72*h*S.card*R) := by
    simp_rw [Z_conditional o hs hL hr hh]
    rw [var_mul]
    exact mul_le_mul_of_nonneg_left (variance_F o hs hh hR hn) (sq_nonneg _)
  simp only [var,av_sub,mean] at ht hv ⊢
  linarith only [ht,hv]

def rad (o : Kind) (S : Finset ℕ) (L h : ℝ) := o.alpha * S.card / mass o S * h / L

lemma mass_pos (o) (hp : 0 < S.card) (hr : Rare S) : 0 < mass o S :=
  lt_of_lt_of_le (mul_pos (Kind.alpha_pos o) (by positivity)) (mass_lower hr o)

lemma rad_nn (o) (hp : 0 < S.card) (hr : Rare S) (hL : 0 < L) (hh : 0 ≤ h) :
    0 ≤ rad o S L h := by
  have := mass_pos o hp hr
  have := Kind.alpha_pos o
  unfold rad
  positivity

lemma rad_mono (o) (hp : 0 < S.card) (hr : Rare S) (hL : 0 < L) :
    Monotone (rad o S L) := by
  have := mass_pos o hp hr
  have := Kind.alpha_pos o
  intro u v huv
  unfold rad
  gcongr

lemma rad_le (o) (hp : 0 < S.card) (hr : Rare S) (hL : 0 < L) (hh : 0 ≤ h) :
    L*rad o S L h ≤ h := by
  unfold rad
  rw [mul_div_cancel₀ _ hL.ne']
  exact mul_le_of_le_one_left hh ((div_le_one (mass_pos o hp hr)).mpr (mass_lower hr o))

lemma rad_small (o) (hp : 0 < S.card) (hr : Rare S) (hL : 2 ≤ L)
    (hh : 0 ≤ h) (hh' : h ≤ 1) : 2*rad o S L h ≤ 1 :=
  (mul_le_mul_of_nonneg_right hL (rad_nn o hp hr (by linarith) hh)).trans
    ((rad_le o hp hr (by linarith) hh).trans hh')

structure Moments (f : State → ℝ) (m δ : ℝ) : Prop where
  bound : Bd f
  avg : mean f = m
  second : mean (fun a => f a ^ 2) ≤ m + m^2 + δ*m^2

def target (o : Kind) (n : ℕ) (L : ℝ) := 4*o.alpha*n/L

theorem moments_Z (o) (hs : ∀ x ∈ S, 0 < x) (hp : 0 < S.card) (hr : Rare S)
    (hL : 2 ≤ L) (hh : 0 < h) (hh' : h ≤ 1)
    (hR : 0 < R) (hn : (S.card:ℝ) = R^2) :
    Moments (Z o S L (rad o S L h) h) (target o S.card L * h^2) (41/R/h) := by
  have hL' : 0 < L := by linarith
  have h₁ := rad_nn o hp hr hL' hh.le
  have h₂ := rad_small o hp hr hL hh.le hh'
  have h₃ := mass_pos o hp hr
  have he := mean_Z o hs hL' h₁ hh.le
  have he' : mean (Z o S L (rad o S L h) h) = target o S.card L * h^2 := by
    rw [he]
    unfold rad target
    field_simp
    ring
  refine ⟨Bd.Z o S L h₁ h₂ hh.le hh',he',?_⟩
  have ht := second_Z o hs hL' h₁ h₂ hh.le hh' hR hn.le
  rw [← he']
  suffices 96*(2*rad o S L h)^2*h*S.card*R ≤ 41/R/h*mean (Z o S L (rad o S L h) h)^2 by
    linarith only [ht,this]
  rw [he,mul_pow (2*rad o S L h) (2*h*mass o S)]
  have hmass : (773/1000)*R^2 ≤ mass o S := by
    rw [← hn]
    exact (mul_le_mul_of_nonneg_right o.alpha_le (by positivity)).trans (mass_lower hr o)
  rw [hn]
  calc
    _ ≤ 41/R/h * ((2*rad o S L h)^2 * (2*h*((773/1000)*R^2))^2) := by
      field_simp
      nlinarith [sq_nonneg (rad o S L h)]
    _ ≤ _ := by gcongr

end Astra963.Near
