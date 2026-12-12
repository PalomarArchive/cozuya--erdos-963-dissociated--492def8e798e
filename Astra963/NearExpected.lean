module

public import Astra963.NearRows

/-! Iterated averages over the two roundings. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

abbrev State := ℝ × Plane

def mean (f : State → ℝ) : ℝ := av (fun u => av (fun t => f (u,t)))

@[simp] lemma mean_const (c : ℝ) : mean (fun _ => c) = c := by simp [mean]

lemma mean_mono {f g : State → ℝ} (hf : Bd f) (hg : Bd g)
    (h : ∀ a, f a ≤ g a) : mean f ≤ mean g := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact av_mono (Bd.av (B:=A) fun x y => hA (x,y)) (Bd.av (B:=B) fun x y => hB (x,y))
    (fun x => av_mono ⟨A,fun y => hA (x,y)⟩ ⟨B,fun y => hB (x,y)⟩ (fun y => h (x,y)))

lemma mean_le {f : State → ℝ} {c : ℝ} (hf : Bd f) (h : ∀ x, f x ≤ c) : mean f ≤ c :=
  (mean_mono hf (Bd.const c) h).trans_eq (mean_const _)

lemma le_mean {f : State → ℝ} {c : ℝ} (hf : Bd f) (h : ∀ x, c ≤ f x) : c ≤ mean f :=
  (mean_const _).symm.le.trans (mean_mono (Bd.const c) hf h)

lemma mean_add (f g : State → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean,av_add]

lemma mean_sub (f g : State → ℝ) : mean (fun x => f x - g x) = mean f - mean g := by
  simp only [mean,av_sub]

lemma mean_mul (c : ℝ) (f : State → ℝ) : mean (fun x => c*f x) = c*mean f := by
  simp only [mean,av_mul]

lemma mean_mul' (f : State → ℝ) (c : ℝ) : mean (fun x => f x*c) = mean f*c := by
  simp only [mean,av_mul']

lemma mean_sum {ι : Type*} (s : Finset ι) (F : State → ι → ℝ) :
    mean (fun x => ∑ i ∈ s, F x i) = ∑ i ∈ s, mean (fun x => F x i) := by
  simp only [mean,av_sum]

def Z (o : Kind) (S : Finset ℕ) (L r h : ℝ) (a : State) : ℝ :=
  ∑ x ∈ S, row o S L r h x a.1 a.2

variable {o : Kind} {S : Finset ℕ} {x : ℕ} {h L r R : ℝ}

lemma Bd.Z (o S L) (hr : 0 ≤ r) (hu : 2*r ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    Bd (Near.Z o S L r h) :=
by
  unfold Near.Z
  apply Bd.sum (F:=fun x (a : State) => Near.row o S L r h x a.1 a.2)
  intro x _
  exact Bd.of_bounds (b:=2) (fun a => row_nn o S L r h x a.1 a.2)
    (fun a => row_bound o S L x a.1 a.2 hr hu hh hh')

def F (S : Finset ℕ) (A : ℕ) (h u : ℝ) :=
  ∑ e ∈ A.divisors, mu e / e * ∑ x ∈ S with e ∣ x, N x e h u

lemma sum_level {A : ℕ} (hh : 0 ≤ h) (x : ℕ) (u : ℝ) :
    (∑ q ∈ box h (x*u), level A x q) =
      ∑ e ∈ A.divisors, if e ∣ x then mu e / e * N x e h u else 0 := by
  unfold level
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  by_cases hd : e ∣ x
  · simp only [hd,true_and,ite_true]
    rw [← sum_filter,sum_const,nsmul_eq_mul,box_card_dvd (Nat.pos_of_mem_divisors he) hh,mul_comm]
    rfl
  simp [hd]

lemma Z_conditional (o) (hs : ∀ x ∈ S, 0 < x) (hL : 0 < L)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (u : ℝ) :
    av (fun t => Z o S L r h (u,t)) = 2*r * F S (o.sieve S) h u := by
  simp only [Z,row,F]
  rw [av_sum, mul_sum]
  conv_rhs =>
    arg 2; ext e
    rw [sum_filter,mul_sum,mul_sum]
  rw [sum_comm (s:=(o.sieve S).divisors)]
  apply sum_congr rfl
  intro x hx
  rw [av_sum]
  simp_rw [av_B o S _ hL (hs x hx) hr]
  rw [← mul_sum,sum_level hh,mul_sum]
  apply sum_congr rfl
  intro e _
  split <;> ring

lemma av_F (o) (hs : ∀ x ∈ S, 0 < x) (h : ℝ) :
    av (F S (o.sieve S) h) = 2*h*mass o S := by
  unfold F mass
  rw [av_sum,mul_sum]
  simp_rw [rho_sum (o.nz S),mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [av_sum,sum_filter]
  apply sum_congr rfl
  intro x hx
  simp_rw [av_mul, av_N (hs _ hx) (Nat.pos_of_mem_divisors he)]
  split <;> ring

lemma mean_Z (o) (hs : ∀ x ∈ S, 0 < x) (hL : 0 < L) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    mean (Z o S L r h) = 2*r*(2*h*mass o S) := by
  unfold mean
  simp_rw [Z_conditional o hs hL hr hh,av_mul,av_F o hs]

lemma variance_F (o : Kind) (hs : ∀ x ∈ S, 0 < x) (hh : 0 ≤ h)
    (hR : 0 < R) (hn : (S.card:ℝ) ≤ R^2) :
    var (F S (o.sieve S) h) ≤ 72*h*S.card*R :=
  first_variance (T:=fun e => S.filter (e ∣ ·)) (m:=mu)
    (fun _ he => Nat.pos_of_mem_divisors he) (fun _ _ => filter_subset _ _)
    (fun e _ => mu_le e) hs hh hR hn

end Astra963.Near
