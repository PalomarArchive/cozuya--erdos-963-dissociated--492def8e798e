module

public import Astra963.Steps

/-! An adjacent averaging walk produces balanced modular labels. -/

@[expose] public section

namespace Astra963.Sweep
open Finset

lemma moving_pair {α : Type*} [AddCommGroup α] (u v : ℕ → α) {i B : ℕ} (hi : i+1 < B)
    (hout : ∀ j, j ≠ i → j ≠ i+1 → v j = u j) :
    ∑ j ∈ range B, v j = ∑ j ∈ range B, u j + (v i + v (i+1) - (u i + u (i+1))) := by
  have hsub : ({i,i+1} : Finset ℕ) ⊆ range B := by
    intro x hx
    simp at hx ⊢
    omega
  have hd : ∑ j ∈ {i,i+1}, (v j-u j) = ∑ j ∈ range B, (v j-u j) := by
    apply sum_subset hsub
    intro j _ hj
    simp at hj
    rw [hout j hj.1 hj.2,sub_self]
  rw [sum_sub_distrib] at hd
  simp only [sum_sub_distrib, sum_pair (show i ≠ i+1 by omega)] at hd
  rw [hd]
  abel

private theorem update_sum (u : ℕ → ℤ) {i B : ℕ} (hi : i+1 < B) (a e : ℤ)
    (ha : u i+u (i+1)+e = 2*a) :
    ∑ j ∈ range B, advance i u a j = ∑ j ∈ range B, u j + e := by
  rw [moving_pair u _ hi (fun j h h' => by simp [advance,h,h'])]
  simp [advance]
  omega

private theorem update_anti {u : ℕ → ℤ} (hu : Antitone u)
    {i : ℕ} {a : ℤ} (ha : u (i+1) ≤ a) (ha' : a ≤ u i) :
    Antitone (advance i u a) := by
  intro j k hjk
  unfold advance
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · exact ha'.trans (hu (by omega))
  · exact (hu (show i+1 ≤ k by omega)).trans ha
  · exact hu hjk

theorem mass_zero {w : List ℕ} (hw : Walk w) (u : ℕ → ℤ)
    (hu : Antitone u) (hp : ∀ i, 0 ≤ u i)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : out w u + ∑ j, e j * weight w j = 0)
    (B : ℕ) (hB : ∀ i ∈ w, i+1 < B) :
    (∑ j ∈ range B, u j) + ∑ j, e j = 0 := by
  induction w generalizing u with
  | nil =>
    have hz₀ : u 0 = 0 := by simpa [out] using hz
    have hv : ∀ j, u j = 0 := fun j => le_antisymm ((hu (Nat.zero_le j)).trans_eq hz₀) (hp j)
    simp [hv]
  | cons i w ih =>
    obtain ⟨a, ha, hq⟩ := peel hw u e hz
    have hh := abs_le.mp (he 0)
    have hle := hu (show i ≤ i+1 by omega)
    have h₁ : u (i+1) ≤ a := by omega
    have h₂ : a ≤ u i := by omega
    have hp' : ∀ j, 0 ≤ advance i u a j := by
      intro j
      unfold advance
      split
      · exact (hp _).trans h₁
      · exact hp j
    have ht := ih hw.2 _ (update_anti hu h₁ h₂) hp' (fun j => e j.succ)
      (fun j => he j.succ) hq (fun j hj => hB j (List.mem_cons_of_mem i hj))
    rw [update_sum u (hB i (by simp)) _ _ ha] at ht
    change _ + ∑ j : Fin (w.length+1), e j = 0
    rw [Fin.sum_univ_succ]
    omega

theorem empty_zero {w : List ℕ} (hw : Walk w)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : out w 0 + ∑ j, e j * weight w j = 0) : e = 0 := by
  induction w with
  | nil => ext i; exact Fin.elim0 i
  | cons i w ih =>
    obtain ⟨a, ha, hq⟩ := peel hw 0 e hz
    simp only [Pi.zero_apply,zero_add] at ha
    have hh := abs_le.mp (he 0)
    have hu : advance i 0 a = 0 := by
      ext j
      simp [advance,show a = 0 by omega]
    rw [hu] at hq
    have ht := ih hw.2 (fun j => e j.succ) (fun j => he j.succ) hq
    ext j
    change Fin (w.length+1) at j
    cases j using Fin.cases with
    | zero => exact show e 0 = 0 by omega
    | succ j => exact congrFun ht j

private theorem scaled_zero {w : List ℕ} (hw : Walk w)
    (x : ℤ) (hx : 0 ≤ x) (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hb : ∑ i, e i = 0) (hz : x*out w unitZ + ∑ j, e j * weight w j = 0) : x = 0 := by
  obtain ⟨B,hB⟩ : ∃ B : ℕ, ∀ i ∈ w, i+1 < B := by
    refine ⟨w.toFinset.sup id + 2,fun i hi => ?_⟩
    have hv : i ≤ w.toFinset.sup id := le_sup (f := id) (List.mem_toFinset.mpr hi)
    omega
  let u := fun j => x*unitZ j
  have hu : Antitone u := by
    intro i j hij
    unfold u unitZ
    split_ifs <;> simp <;> omega
  have hp : ∀ j, 0 ≤ u j := by
    intro j
    unfold u unitZ
    split <;> simp [hx]
  rw [← out_mul] at hz
  have hm := mass_zero hw u hu hp e he hz (B+1) (fun i hi => by have := hB i hi; omega)
  rw [hb] at hm
  simpa [u,unitZ,mul_ite] using hm

theorem relation_zero {w : List ℕ} (hw : Walk w)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hb : ∑ i, e i = 0) (hd : out w unitZ ∣ ∑ j, e j * weight w j) : e = 0 := by
  obtain ⟨x,hx⟩ := hd
  have hx₀ : x = 0 := by
    rcases le_total 0 x with h|h
    · apply scaled_zero hw x h (-e) (by simpa using he) (by simp [hb])
      simp only [Pi.neg_apply, neg_mul,sum_neg_distrib,hx]
      ring
    · have := scaled_zero hw (-x) (by omega) e he hb (by rw [hx]; ring)
      omega
  apply empty_zero hw e he
  have hout : out w 0 = 0 := by simpa using! out_mul w 0 0
  rw [hout,hx,hx₀,mul_zero,zero_add]

theorem modular {w : List ℕ} (hw : Walk w) (hq : 0 < out w unitZ) :
    ∃ c : Fin w.length → ℕ, (∀ i, c i < (out w unitZ).toNat) ∧
       BalancedModular (out w unitZ).toNat c := by
  let q := out w unitZ
  let c := fun i => (weight w i % q).toNat
  have hr (i) : (c i : ℤ) = weight w i % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  refine ⟨c,fun i => ?_,?_⟩
  · have := Int.emod_lt_of_pos (weight w i) hq
    have := hr i
    unfold q at *
    omega
  · intro e he hb hd
    rw [Int.toNat_of_nonneg hq.le] at hd
    apply relation_zero hw e he hb
    have h : out w unitZ ∣ (∑ j, e j * weight w j) - (∑ j, e j * (c j : ℤ)) := by
      rw [← sum_sub_distrib]
      apply dvd_sum
      intro j _
      rw [← mul_sub,hr]
      exact dvd_mul_of_dvd_right Int.dvd_self_sub_emod _
    exact (dvd_sub_left hd).mp h

end Astra963.Sweep
