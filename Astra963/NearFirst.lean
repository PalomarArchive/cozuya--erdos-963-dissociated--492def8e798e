module

public import Astra963.NearMoment

/-! First rounding. Group the Möbius terms by the divisor e before
estimating their variance. This keeps the frequencies in each group
scaled by a common factor and allows a summable e^(-3/2) norm bound. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {S : Finset ℕ} {x y e : ℕ} {h R : ℝ}

def N (x e : ℕ) (h u : ℝ) := W (h/e) (x*u/e)

lemma Bd.N (x e : ℕ) (hh : 0 ≤ h) : Bd (Near.N x e h) :=
  Bd.W (by positivity : 0 ≤ h/e) _

lemma av_N (hx : 0 < x) (he : 0 < e) (h : ℝ) : av (N x e h) = 2*(h/e) := by
  unfold N
  apply av_W (t:=2*h/x)
  intro u
  field_simp

private lemma av_NN (x : ℕ) (hy : 0 < y) (he : 0 < e) (hh : 0 ≤ h) :
    av (fun u => N x e h u * N y e h u) ≤ (2*(h/e)+1/(den x y:ℝ))*av (N y e h) := by
  have hb : 0 < (den x y:ℝ) := by exact_mod_cast den_pos x hy
  apply av_W_mul_le (f:=fun u => (x:ℝ)*u/e) hb (by positivity)
    (Bd.N y e hh) (fun u => W_nn (by positivity) _)
  intro k
  obtain ⟨t,⟨j,hj⟩,⟨i,hi⟩⟩ := phase_step x hy k
  refine ⟨(e:ℝ)*t,fun u => ⟨j,?_⟩,?_⟩
  · rw [add_assoc,← hj]
    field_simp
  intro u
  unfold N
  rw [show (y:ℝ)*(u+e*t)/e = y*u/e + i by rw [← hi]; field_simp]
  exact W_shift _ _ _

private lemma cov_N (hx : 0 < x) (hy : 0 < y) (he : 0 < e) (hh : 0 ≤ h) :
    av (fun u => N x e h u*N y e h u) - av (N x e h)*av (N y e h) ≤
      2*(h/e)*link x y := by
  rw [av_N hx he,av_N hy he,link]
  split
  · have ht := av_NN x hy he hh
    rw [av_N hy he] at ht
    linarith
  rw [av_congr (g:=fun u => N y e h u*N x e h u) (fun u => mul_comm _ _)]
  have ht := av_NN y hx he hh
  rw [av_N hx he] at ht
  linarith

theorem var_N_sum (hs : ∀ x ∈ S, 0 < x) (he : 0 < e) (hh : 0 ≤ h)
    (hr : 0 < R) (hn : (S.card:ℝ) ≤ R^2) :
    var (fun u => ∑ x ∈ S, N x e h u) ≤ 8*h*S.card*R/e := by
  rw [var_sum S (fun x => N x e h)]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, 2*(h/e)*link x y := by
      exact sum_le_sum fun _ hx => sum_le_sum fun _ hy => cov_N (hs _ hx) (hs _ hy) he hh
    _ = 2*(h/e) * ∑ x ∈ S, ∑ y ∈ S, link x y := by simp_rw [mul_sum]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (sum_link hs hr hn) (by positivity : 0 ≤ 2*(h/e))).trans
      exact le_of_eq (by ring)

theorem first_variance {D : Finset ℕ} (hd : ∀ e ∈ D, 0 < e)
    {T : ℕ → Finset ℕ} (ht : ∀ e ∈ D, T e ⊆ S)
    {m : ℕ → ℝ} (hm : ∀ e ∈ D, |m e| ≤ 1)
    (hs : ∀ x ∈ S, 0 < x) (hh : 0 ≤ h) (hr : 0 < R) (hn : (S.card:ℝ) ≤ R^2) :
    var (fun u => ∑ e ∈ D, m e / e * ∑ x ∈ T e, N x e h u) ≤ 72*h*S.card*R := by
  let f (e : ℕ) (u : ℝ) := m e / e * ∑ x ∈ T e, N x e h u
  have hb (e) (_ : e ∈ D) : Bd (f e) :=
    (Bd.const _).mul (Bd.sum (F:=fun x => N x e h) (fun x _ => Bd.N x e hh))
  let K := 8*h*S.card*R
  have hV (e) (he : e ∈ D) : var (f e) ≤ K * wt e ^ 2 := by
    have he' := hd e he
    have hc : ((T e).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card (ht e he)
    have hm' : (m e)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hm e he) 2
    unfold f
    rw [var_mul, wt_sq he']
    apply (mul_le_mul_of_nonneg_left
      (var_N_sum (fun x hx => hs _ (ht _ he hx)) he' hh hr (hc.trans hn)) (sq_nonneg _)).trans
    rw [div_pow]
    calc
      _ ≤ 1/(e:ℝ)^2 * (8*h*S.card*R/e) := by gcongr
      _ = K * (1/(e:ℝ)^3) := by unfold K; ring
  apply (var_mix f wt hb (fun _ he => wt_pos (hd _ he)) hV).trans
  have hw : 0 ≤ ∑ e ∈ D, wt e := sum_nonneg fun e he => (wt_pos (hd _ he)).le
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw (wt_sum hd) 2)
    (show 0 ≤ K by unfold K; positivity)).trans
  exact le_of_eq (by unfold K; ring)

end Astra963.Near
