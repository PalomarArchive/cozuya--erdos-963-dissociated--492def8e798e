module

public import Astra963.NearParallel

/-! Group the second roundings by their positive input x. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {G : Type} [AddCommGroup G]

def cov (f g : G → ℝ) := av (fun t => f t * g t) - av f * av g

lemma cov_comm (f g : G → ℝ) : cov f g = cov g f := by
  unfold cov
  simp_rw [mul_comm (f _) (g _), mul_comm (av f)]

lemma cov_sum {ι κ : Type} (s : Finset ι) (t : Finset κ) (f : ι → G → ℝ) (g : κ → G → ℝ) :
    cov (fun u => ∑ i ∈ s, f i u) (fun u => ∑ j ∈ t, g j u) =
      ∑ j ∈ t, ∑ i ∈ s, cov (f i) (g j) := by
  rw [sum_comm]
  unfold cov
  simp_rw [sum_mul_sum, av_sum, sum_sub_distrib]
  rw [sum_mul_sum]

variable {o : Kind} {S : Finset ℕ} {x y : ℕ} {q s : ℤ} {h r L : ℝ}

def row (o : Kind) (S : Finset ℕ) (L r h : ℝ) (x : ℕ) (u : ℝ) (t : Plane) :=
  ∑ q ∈ box h (x*u), B o S L r x q t

lemma row_nn (o S L r h x u t) : 0 ≤ row o S L r h x u t :=
  sum_nonneg fun _ _ => B_nn ..

lemma row_bound (o S L x u t) (hr : 0 ≤ r) (hu : 2*r ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    row o S L r h x u t ≤ 2 := by
  apply (sum_le_sum (s:=box h (x*u)) fun q _ => B_one o S L x q t hr hu).trans
  rw [sum_const,nsmul_eq_mul,mul_one,box_card hh]
  exact W_two hh' _

lemma Bd.row (o S L x u) (hr : 0 ≤ r) (hu : 2*r ≤ 1) :
    Bd (Near.row o S L r h x u) :=
  Bd.sum (F:=fun q => Near.B o S L r x q) fun _ _ => Bd.B o S L x _ hr hu

lemma cov_B_zero (o S) (hL : 0 < L) (hx : 0 < x) (hr : 0 ≤ r) (hu : 2*r ≤ 1)
    (hi : ¬ parallel x q y s) : cov (B o S L r x q) (B o S L r y s) = 0 :=
  sub_eq_zero.mpr (av_BB_ind o S hL hx hr hu hi)

lemma row_diag (o S u) (hL : 0 < L) (hx : 0 < x) (hr : 0 ≤ r) (hu : 2*r ≤ 1) :
    cov (row o S L r h x u) (row o S L r h x u) ≤ av (row o S L r h x u) := by
  unfold row
  rw [cov_sum _ _ (B o S L r x) (B o S L r x),av_sum]
  apply sum_le_sum
  intro s hs
  rw [sum_eq_single_of_mem s hs]
  · have hb := Bd.B o S L x s hr hu
    unfold cov
    apply (sub_le_self _ (mul_self_nonneg _)).trans
    exact av_mono (hb.mul hb) hb (fun t =>
      mul_le_of_le_one_right (B_nn ..) (B_one o S L x s t hr hu))
  intro q _ hne
  exact cov_B_zero o S hL hx hr hu (fun hh =>
    hne (mul_left_cancel₀ (by omega : (x:ℤ) ≠ 0) (Eq.symm hh)))

lemma row_pair (o u) (hm : y ∈ S) (hL : 0 < L) (hx : 0 < x) (hxy : x < y)
    (hr : 0 ≤ r) (hu : 2*r ≤ 1) (hh : 0 ≤ h) :
    cov (row o S L r h x u) (row o S L r h y u) ≤ 3*(2*r)^2 * N y (den x y) h u := by
  have hy := hx.trans hxy
  unfold row
  rw [cov_sum _ _ (B o S L r x) (B o S L r y),N,← box_card_dvd (den_pos _ hy) hh]
  let Q := box h (x*u)
  let Y := box h (y*u)
  let M := 3*(2*r)^2
  have hm0 : 0 ≤ M := by unfold M; positivity
  let D := fun s : ℤ => (den x y:ℤ) ∣ s
  have he : M * ((Y.filter D).card:ℝ) = ∑ s ∈ Y, if D s then M else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [he]
  apply sum_le_sum
  intro s _
  by_cases hs : ∃ q ∈ Q, parallel x q y s
  · obtain ⟨q,hq,hp⟩ := hs
    rw [ite_eq_left (show D s from reduce_dvd hy (hp.reduce hy)),sum_eq_single_of_mem q hq]
    · apply (sub_le_self _ (mul_nonneg
        (le_av (Bd.B o S L x q hr hu) (fun _ => B_nn ..))
        (le_av (Bd.B o S L y s hr hu) (fun _ => B_nn ..)))).trans
      exact av_BB_par hx hxy hm hp hL hr hu
    intro q' _ hne
    apply cov_B_zero o S hL hx hr hu
    intro hp'
    exact hne (mul_left_cancel₀ (by omega : (y:ℤ) ≠ 0)
      (Eq.trans (Eq.symm hp') hp))
  rw [sum_eq_zero (fun q hq => cov_B_zero o S hL hx hr hu (fun hp => hs ⟨q,hq,hp⟩))]
  split <;> simp [hm0]

private lemma av_row_pair_lt (o) (hm : y ∈ S) (hL : 0 < L) (hx : 0 < x) (hxy : x < y)
    (hr : 0 ≤ r) (hu : 2*r ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    av (fun u => cov (row o S L r h x u) (row o S L r h y u)) ≤ 6*(2*r)^2*h*link x y := by
  have hb (x u t) : |row o S L r h x u t| ≤ 2 := by
    rw [abs_of_nonneg (row_nn ..)]
    exact row_bound o S L x u t hr hu hh hh'
  have hb' (x) : Bd (fun u => av (row o S L r h x u)) := Bd.av (hb x)
  have h₀ : Bd (fun u => av (fun t => row o S L r h x u t * row o S L r h y u t)) :=
    Bd.av (B:=2*2) fun u t => by
      rw [abs_mul]
      exact mul_le_mul (hb x u t) (hb y u t) (abs_nonneg _) (by norm_num)
  apply (av_mono (h₀.sub ((hb' x).mul (hb' y)))
    ((Bd.const _).mul (Bd.N y (den x y) hh)) (fun u => row_pair o u hm hL hx hxy hr hu hh)).trans
  have hy := hx.trans hxy
  rw [av_mul,av_N hy (den_pos x hy),link,ite_eq_left hxy.le]
  exact le_of_eq (by ring)

lemma av_row_pair (o) (hx : 0 < x) (hy : 0 < y) (hm : x ∈ S) (hm' : y ∈ S)
    (hne : x ≠ y) (hL : 0 < L) (hr : 0 ≤ r) (hu : 2*r ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    av (fun u => cov (row o S L r h x u) (row o S L r h y u)) ≤ 6*(2*r)^2*h*link x y := by
  rcases lt_or_gt_of_ne hne with hxy|hxy
  · exact av_row_pair_lt o hm' hL hx hxy hr hu hh hh'
  simp_rw [cov_comm (row o S L r h x _), link_comm x y]
  exact av_row_pair_lt o hm hL hy hxy hr hu hh hh'

end Astra963.Near
