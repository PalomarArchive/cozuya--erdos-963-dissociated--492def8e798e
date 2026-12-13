module

public import Astra963.NearDen

/-! Elementary second-moment identities and a weighted bound for sums. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {G : Type} [AddCommGroup G] {ι : Type}

def var (f : G → ℝ) := av (fun x => f x ^ 2) - av f ^ 2

lemma var_eq (f : G → ℝ) :
    var f = av (fun x => (f x - av f)^2) := by
  simp_rw [sub_sq, av_add, av_sub,av_mul',av_mul,av_const]
  unfold var
  ring

lemma var_mul (c : ℝ) (f : G → ℝ) :
    var (fun x => c*f x) = c^2 * var f := by
  simp only [var, mul_pow, av_mul]
  ring

lemma av_square_sum (S : Finset ι) (f : ι → G → ℝ) :
    av (fun u => (∑ i ∈ S, f i u)^2) =
      ∑ i ∈ S, ∑ j ∈ S, av (fun u => f i u * f j u) := by
  simp_rw [sq,sum_mul_sum,av_sum]

lemma var_sum (S : Finset ι) (f : ι → G → ℝ) :
    var (fun u => ∑ i ∈ S, f i u) =
      ∑ i ∈ S, ∑ j ∈ S, (av (fun u => f i u*f j u) - av (f i)*av (f j)) := by
  rw [var, av_square_sum,av_sum,sq,sum_mul_sum]
  simp_rw [sum_sub_distrib]

lemma av_pair_bound {f g : G → ℝ} (hf : Bd f) (hg : Bd g) {s t K : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h1 : av (fun x => f x ^ 2) ≤ K*s^2)
    (h2 : av (fun x => g x ^ 2) ≤ K*t^2) :
    av (fun x => f x*g x) ≤ K*s*t := by
  have h₀ := le_av ((((Bd.const t).mul hf).sub ((Bd.const s).mul hg)).sq)
    (fun _ => sq_nonneg _)
  have he (x : G) : (t*f x - s*g x)^2 =
      t^2 * f x^2 - (2*t*s)*(f x*g x) + s^2 * g x^2 := by ring
  simp only [he,av_add,av_sub,av_mul] at h₀
  apply le_of_mul_le_mul_left _ (show 0 < 2*t*s by positivity)
  linarith only [h₀,mul_le_mul_of_nonneg_left h1 (sq_nonneg t),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg s)]

theorem var_mix {S : Finset ι} (f : ι → G → ℝ) (w : ι → ℝ) {K : ℝ}
    (hf : ∀ i ∈ S, Bd (f i)) (hw : ∀ i ∈ S, 0 < w i)
    (h : ∀ i ∈ S, var (f i) ≤ K*w i^2) :
    var (fun x => ∑ i ∈ S, f i x) ≤ K*(∑ i ∈ S, w i)^2 := by
  rw [var_eq,av_sum]
  simp_rw [← sum_sub_distrib]
  let F (i : ι) (x : G) := f i x - av (f i)
  have hF (i) (hi : i ∈ S) : Bd (F i) := (hf i hi).sub (Bd.const _)
  change av (fun x => (∑ i ∈ S, F i x)^2) ≤ _
  rw [av_square_sum, sq, ← mul_assoc,mul_sum S w K,sum_mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  exact av_pair_bound (hF i hi) (hF j hj) (hw i hi) (hw j hj)
    ((var_eq _).symm.le.trans (h i hi)) ((var_eq _).symm.le.trans (h j hj))

def wt (e : ℕ) : ℝ := 1/((e:ℝ)*√(e:ℝ))

lemma wt_pos {e : ℕ} (he : 0 < e) : 0 < wt e := by unfold wt; positivity

lemma wt_sq {e : ℕ} (he : 0 < e) : wt e^2 = 1/(e:ℝ)^3 := by
  rw [wt,div_pow,one_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

private lemma telescopes {e : ℕ} (he : 1 ≤ e) :
    wt (e+1) ≤ 2/√(e:ℝ) - 2/√(↑(e+1):ℝ) := by
  have ha : 0 < (e:ℝ) := by exact_mod_cast he
  have hb : 0 < (↑(e+1):ℝ) := by positivity
  let a := √(e:ℝ)
  let b := √(↑(e+1):ℝ)
  have ha' : 0 < a := by unfold a; positivity
  have hb' : 0 < b := by unfold b; positivity
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have heq : b^2 - a^2 = 1 := by
    rw [show b^2 = (↑(e+1):ℝ) from Real.sq_sqrt hb.le,
      show a^2 = (e:ℝ) from Real.sq_sqrt ha.le]
    push_cast
    ring
  change 1/((↑(e+1):ℝ)*b) ≤ 2/a - 2/b
  rw [← show b^2 = (↑(e+1):ℝ) from Real.sq_sqrt hb.le]
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < b+a by positivity)
  nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_left hab ha'.le,
    mul_le_mul_of_nonneg_left hab hb'.le, congrArg (fun z => 2*b^2*z) heq]

theorem wt_sum {S : Finset ℕ} (h : ∀ e ∈ S, 0 < e) : (∑ e ∈ S, wt e) ≤ 3 := by
  let N := S.sup id + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  have hs : S ⊆ Ico 1 (N+1) := fun i hi =>
    mem_Ico.mpr ⟨h _ hi,by have hh : i ≤ S.sup id := le_sup (f:=id) hi; unfold N; omega⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => (wt_pos (mem_Ico.mp hi).1).le)).trans
  rw [sum_Ico_eq_sub _ (show 1 ≤ N+1 by omega),sum_range_succ',sum_range_one,add_sub_cancel_right,
    sum_range_eq_add_Ico _ hN]
  let f := fun i : ℕ => -2/√(i:ℝ)
  have hh : (∑ i ∈ Ico 1 N, wt (i+1)) ≤ f N - f 1 := by
    rw [← sum_Ico_sub _ hN]
    apply sum_le_sum
    intro i hi
    unfold f
    rw [neg_div,neg_div,neg_sub_neg]
    exact telescopes (mem_Ico.mp hi).1
  have h₁ : wt (0+1) = 1 := by simp [wt]
  have h₂ : f 1 = -2 := by simp [f]
  have h₃ : f N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  linarith

end Astra963.Near
