module

public import Astra963.Residues

/-! The same walk with an integral nonzero terminal condition. Subtract the
terminal height from all slots to use the existing divisibility argument.
The raw labels here are all congruent to minus two to the word length. -/

@[expose] public section

namespace Astra963.Sweep
open Finset

private lemma out_const (w : List ℕ) (y : ℤ) :
    out w (fun _ => y) = 2^w.length*y := by
  induction w generalizing y with
  | nil => simp [out]
  | cons i w ih =>
    have h : twice i (fun _ => y) = fun _ => 2*y := by
      funext j
      simp [twice,two_mul]
    rw [out,h,ih,List.length_cons,pow_succ]
    ring

private lemma const_zero {w : List ℕ} (hw : Walk w) (z : ℤ)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : out w (fun _ => z) + ∑ j, e j * weight w j = 0) : e = 0 := by
  induction w with
  | nil => ext i; exact Fin.elim0 i
  | cons i w ih =>
    obtain ⟨a, ha, hq⟩ := peel hw _ e hz
    have hh := abs_le.mp (he 0)
    have hu : advance i (fun _ => z) a = fun _ => z := by
      ext j
      simp [advance,show a = z by omega]
    rw [hu] at hq
    have ht := ih hw.2 (fun j => e j.succ) (fun j => he j.succ) hq
    ext j
    change Fin (w.length+1) at j
    cases j using Fin.cases with
    | zero => exact show e 0 = 0 by omega
    | succ j => exact congrFun ht j

private lemma mass_nonpos {w : List ℕ} (hw : Walk w) (u : ℕ → ℤ)
    (hu : Antitone u)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : out w u + ∑ j, e j * weight w j = 0)
    (B : ℕ) (hB : ∀ i ∈ w, i+1 < B) :
    (∑ j ∈ range B, u j) + ∑ j, e j ≤ 0 := by
  induction w generalizing u with
  | nil =>
    have hz₀ : u 0 = 0 := by simpa [out] using hz
    rw [show ∑ j, e j = 0 by simp,add_zero]
    exact sum_nonpos fun j _ => (hu (Nat.zero_le j)).trans_eq hz₀
  | cons i w ih =>
    obtain ⟨a, ha, hq⟩ := peel hw u e hz
    have hh := abs_le.mp (he 0)
    have hle := hu (show i ≤ i+1 by omega)
    have h₁ : u (i+1) ≤ a := by omega
    have h₂ : a ≤ u i := by omega
    have hu' : Antitone (advance i u a) := by
      intro j k hjk
      unfold advance
      split_ifs with h₃ h₄ h₅
      · exact le_rfl
      · exact h₂.trans (hu (by omega))
      · exact (hu (show i+1 ≤ k by omega)).trans h₁
      · exact hu hjk
    have ht := ih hw.2 _ hu' (fun j => e j.succ)
      (fun j => he j.succ) hq (fun j hj => hB j (List.mem_cons_of_mem i hj))
    rw [moving_pair u _ (hB i (by simp)) (fun j h h' => by simp [advance,h,h'])] at ht
    simp only [advance, ↓reduceIte, or_true, true_or] at ht
    change _ + ∑ j : Fin (w.length+1), e j ≤ 0
    rw [Fin.sum_univ_succ]
    omega

private lemma max_zero {w : List ℕ} (hw : Walk w) (B : ℕ) (hp : 0 < B)
    (hB : ∀ i ∈ w, i+1 < B) (x y : ℤ) (hx : 0 ≤ x)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hy : ∑ i, e i = (B:ℤ)*y)
    (hz : x*out w unitZ + ∑ j, e j * weight w j = 2^w.length*y) : e = 0 := by
  let u := fun j => x*unitZ j + (-1:ℤ)*y
  have hu : Antitone u := by
    intro i j hij
    unfold u unitZ
    split_ifs <;> simp <;> omega
  have hv : out w u + ∑ j, e j * weight w j = 0 := by
    rw [show out w u = _ from out_lin w unitZ (fun _ => y) x (-1),out_const]
    omega
  have hm := mass_nonpos hw u hu e he hv B hB
  rw [hy] at hm
  have hs : ∑ j ∈ range B, u j = x + -((B:ℤ)*y) := by
    simp [u,sum_add_distrib,unitZ,mul_ite,hp]
  rw [hs] at hm
  have hx₀ : x = 0 := by omega
  apply const_zero hw (-y) e he
  simpa [u,hx₀] using hv

private lemma odd_cancel {b : ℤ} (h : Odd b) (r : ℕ) (s : ℤ)
    (hs : b ∣ 2^r * s) : b ∣ s := by
  induction r with
  | zero => simpa using hs
  | succ r ih =>
    rw [pow_succ',mul_assoc] at hs
    obtain ⟨k,hk⟩ := h
    have hh : b ∣ b * (2^r*s) - k*(2*(2^r*s)) :=
      dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hs _)
    rw [show b*(2^r*s) - k*(2*(2^r*s)) = 2^r*s by rw [hk]; ring] at hh
    exact ih hh

/-- Ordinary dissociation modulo K times the balanced modulus. -/
theorem uniform_modular {w : List ℕ} (hw : Walk w) (K : ℕ) (ho : Odd (K:ℤ))
    (hK : ∀ i ∈ w, i+1 < K)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hd : (K:ℤ)*out w unitZ ∣ ∑ j, e j * ((K:ℤ)*weight w j-2^w.length)) :
    e = 0 := by
  have hp : 0 < K := by
    obtain ⟨k,hk⟩ := ho
    omega
  have hk : (K:ℤ) ≠ 0 := by omega
  obtain ⟨z,hz⟩ := hd
  have hs : (K:ℤ)*(∑ j, e j*weight w j) - 2^w.length*(∑ j, e j) =
      (K:ℤ)*out w unitZ*z := by
    rw [← hz,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hb : (K:ℤ) ∣ 2^w.length*(∑ j, e j) := by
    refine ⟨(∑ j, e j*weight w j) - out w unitZ*z, ?_⟩
    linear_combination -hs
  obtain ⟨y,hy⟩ := odd_cancel ho _ _ hb
  rw [hy] at hs
  have hxy : (-z)*out w unitZ + ∑ j, e j*weight w j = 2^w.length*y := by
    apply mul_left_cancel₀ hk
    linear_combination hs
  rcases le_total 0 (-z) with h|h
  · exact max_zero hw K hp hK (-z) y h e he hy hxy
  · have hh := max_zero hw K hp hK z (-y) (by omega) (-e)
      (by simpa using he) (by simp [hy]) (by
        simp only [Pi.neg_apply,neg_mul,sum_neg_distrib]
        linear_combination -hxy)
    simpa using hh

end Astra963.Sweep

#print axioms Astra963.Sweep.uniform_modular
