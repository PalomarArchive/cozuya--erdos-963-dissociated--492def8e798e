module

public import Mathlib.Tactic.LinearCombination
public import Astra963.NearWindow
public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.Real.Sqrt

/-! Reduced denominators and their sum over an arbitrary set. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

def den (x y : ℕ) : ℕ := y / x.gcd y

variable {x y b : ℕ}

lemma den_pos (x : ℕ) (hy : 0 < y) : 0 < den x y :=
  Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hy)

lemma gcd_den (x y : ℕ) : x.gcd y * den x y = y :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

lemma gcd_num (x y : ℕ) : x.gcd y * den y x = x := by
  rw [Nat.gcd_comm,gcd_den]

lemma den_cross (x y : ℕ) : x * den x y = y * den y x := by
  calc
    _ = x.gcd y * den y x * den x y := by rw [gcd_num]
    _ = _ := by rw [mul_right_comm,gcd_den]

lemma den_coprime (x : ℕ) (hy : 0 < y) : (den y x).Coprime (den x y) := by
  unfold den
  rw [Nat.gcd_comm y x]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hy)

lemma den_le (h : x ≤ y) : den y x ≤ den x y := by
  unfold den
  rw [Nat.gcd_comm]
  exact Nat.div_le_div_right h

lemma den_lt (h : x < y) : den y x < den x y := by
  by_contra! hh
  have hm := Nat.mul_le_mul_left (x.gcd y) hh
  rw [gcd_den,gcd_num] at hm
  omega

/-- A single translation moving one normalized phase by k/b and fixing
the other modulo integers. -/
lemma phase_step (x : ℕ) (hy : 0 < y) (k : ℤ) :
    ∃ t : ℝ, (∃ j : ℤ, (x:ℝ)*t = k/(den x y:ℝ)+j) ∧
      (∃ i : ℤ, (y:ℝ)*t = i) := by
  let a := den y x
  let b := den x y
  have hb : 0 < (b:ℝ) := by exact_mod_cast den_pos x hy
  have hy' : 0 < (y:ℝ) := by positivity
  have hcop : a.gcd b = 1 := (den_coprime x hy).gcd_eq_one
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hcop] at h
  have hz : (1:ℝ) = a * (a.gcdA b:ℝ) + b * (a.gcdB b:ℝ) := by exact_mod_cast h
  have he : (x:ℝ)*b = y*(a:ℝ) := by exact_mod_cast den_cross x y
  refine ⟨(k:ℝ)*a.gcdA b/y,⟨-(k*a.gcdB b),?_⟩,⟨k*a.gcdA b,?_⟩⟩
  · change (x:ℝ)*_ = (k:ℝ)/b+_
    push_cast
    field_simp
    linear_combination (k:ℝ)*(a.gcdA b:ℝ)*he - (k:ℝ)*y*hz
  push_cast
  field_simp

def link (x y : ℕ) : ℝ := if x ≤ y then 1/(den x y:ℝ) else 1/(den y x:ℝ)

lemma link_nn (x y : ℕ) : 0 ≤ link x y := by unfold link; split <;> positivity

lemma link_comm (x y : ℕ) : link x y = link y x := by
  rcases lt_trichotomy x y with h|h|h
  · simp [link,h.le,h.not_ge]
  · rw [h]
  simp [link,h.le,h.not_ge]

variable {S : Finset ℕ}

private lemma den_card (hp : ∀ x ∈ S, 0 < x) (y b : ℕ) (hb : 0 < b) :
    (S.filter (fun x => x ≤ y ∧ den x y = b)).card ≤ b := by
  apply le_trans _ (by simp : (Icc 1 b).card ≤ b)
  apply card_le_card_of_injOn (den y)
  · intro x hx
    obtain ⟨hx,hxy,he⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨den_pos y (hp _ hx), (den_le hxy).trans_eq he⟩
  intro x hx z hz he
  have h₁ := (mem_filter.mp hx).2.2
  have h₂ := (mem_filter.mp hz).2.2
  apply Nat.eq_of_mul_eq_mul_right hb
  rw [← h₁,den_cross,he,← den_cross,h₁,h₂]

private lemma sum_den (hp : ∀ x ∈ S, 0 < x) (hy : 0 < y)
    {R : ℝ} (hr : 0 < R) (hn : (S.card:ℝ) ≤ R^2) :
    (∑ x ∈ S, if x ≤ y then 1/(den x y:ℝ) else 0) ≤ 2*R := by
  let K := Icc 1 ⌊R⌋₊
  let g (x b : ℕ) := if x ≤ y ∧ den x y = b then 1/(b:ℝ) else 0
  have h₁ (b) (hb : b ∈ K) : (∑ x ∈ S, g x b) ≤ 1 := by
    have hb' : 0 < b := (mem_Icc.mp hb).1
    unfold g
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast den_card hp y b hb'
  calc
    _ ≤ ∑ x ∈ S, (1/R + ∑ b ∈ K, g x b) := by
      apply sum_le_sum
      intro x _
      have hnn (b : ℕ) (_ : b ∈ K) : 0 ≤ g x b := by unfold g; split <;> positivity
      have hz := sum_nonneg hnn
      split
      next hxy =>
        by_cases h : (den x y:ℝ) ≤ R
        · have hm : den x y ∈ K := mem_Icc.mpr ⟨den_pos x hy,(Nat.le_floor_iff hr.le).mpr h⟩
          have hl := single_le_sum hnn hm
          simpa [g,hxy] using hl.trans (le_add_of_nonneg_left (by positivity : 0 ≤ 1/R))
        exact (one_div_le_one_div_of_le hr (le_of_not_ge h)).trans (le_add_of_nonneg_right hz)
      positivity
    _ ≤ (S.card:ℝ)/R + ∑ _b ∈ K, (1:ℝ) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one_div,sum_comm]
      exact add_le_add le_rfl (sum_le_sum h₁)
    _ ≤ 2*R := by
      have h₂ : (S.card:ℝ)/R ≤ R := by rwa [div_le_iff₀ hr, ← sq]
      simp [K]
      linarith [Nat.floor_le hr.le]

theorem sum_link (hp : ∀ x ∈ S, 0 < x)
    {R : ℝ} (hr : 0 < R) (hn : (S.card:ℝ) ≤ R^2) :
    (∑ x ∈ S, ∑ y ∈ S, link x y) ≤ 4*S.card*R := by
  let F (x y : ℕ) : ℝ := if x ≤ y then 1/(den x y:ℝ) else 0
  have hh : (∑ y ∈ S, ∑ x ∈ S, F x y) ≤ (S.card:ℝ)*(2*R) := by
    simpa [F] using sum_le_sum (s:=S) (fun y hy => sum_den hp (hp _ hy) hr hn)
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (F x y + F y x) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : x ≤ y
      · rw [link,ite_eq_left h]
        unfold F
        rw [ite_eq_left h]
        exact le_add_of_nonneg_right (by split <;> positivity)
      simp [link,F,h,le_of_not_ge h]
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (s:=S) (t:=S) (f:=F)]
      linarith

end Astra963.Near
