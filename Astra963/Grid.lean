module

public import Astra963.Imports

/-!
Exact finite grids for the stronger sampling lemma. All expectations are
averages over finite sets. The preliminary modulus may be highly composite.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Astra963.Grid
noncomputable section

variable {P : ℕ} [NeZero P]

def res (u : ZMod P) (x : ℕ) : ℕ := (u * x).val

def hit (s : ℕ) (u : ZMod P) (x : ℕ) : ℝ :=
  if s * res u x < P then 1 else 0

def aligned (u : ZMod P) (x y : ℕ) : ℝ :=
  if y * res u x = x * res u y then 1 else 0

omit [NeZero P] in
theorem hit_nn (s : ℕ) (u : ZMod P) (x : ℕ) : 0 ≤ hit s u x := by
  unfold hit; split <;> norm_num

def shift (u : ZMod P) (t j : ℕ) := u + (j : ZMod P) * t

private theorem shift_eq {x t a m : ℕ} (hd : t*x = m*a)
    (u : ZMod P) (j : ℕ) :
    res (shift u t j) x ≡ res u x + m*(a*j) [MOD P] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold res shift
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h : (t : ZMod P) * (x : ZMod P) = m*a := by rw [← Nat.cast_mul, ← Nat.cast_mul, hd]
  linear_combination (j : ZMod P) * h

omit [NeZero P] in
theorem shift_fixed {y t : ℕ} (ht : t*y=P) (u : ZMod P) (j : ℕ) :
    res (shift u t j) y = res u y := by
  unfold res shift
  have he : (t : ZMod P) * y = 0 := by
    rw [← Nat.cast_mul, ht, ZMod.natCast_self]
  congr 1
  linear_combination (j : ZMod P) * he

private theorem grid {x t a b m : ℕ} (hm : 0 < m) (hP : m*b=P)
    (hd : t*x=m*a) (hab : b.Coprime a) (u : ZMod P) :
    ∃ e : Equiv.Perm (Fin b), ∀ j : Fin b, (e j).val = res (shift u t j) x / m := by
  let v := fun j : Fin b => res (shift u t j) x
  have hv : ∀ j, v j / m < b := by
    intro j
    rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm b, hP]
    exact ZMod.val_lt _
  let f := fun j : Fin b => (⟨_,hv j⟩ : Fin b)
  have hres : ∀ j, v j ≡ res u x + m*(a*j.val) [MOD P] := fun j => shift_eq hd u _
  have hl : ∀ j, v j % m = res u x % m := by
    intro j
    have h := (hres j).of_dvd (show m ∣ P from ⟨b,hP.symm⟩)
    exact h.trans (by simp [Nat.ModEq])
  have hf : Function.Injective f := by
    intro i j he
    have heq : v i / m = v j / m := congrArg Fin.val he
    have he' : v i = v j := by
      have h := Nat.div_add_mod (v i) m
      rw [heq, hl i, ← hl j, Nat.div_add_mod] at h
      exact h.symm
    have hh := (hres i).symm.trans (he' ▸ hres j)
    have hh := hh.of_dvd (dvd_of_eq hP)
    have e := Nat.ModEq.cancel_left_of_coprime hab
      (Nat.ModEq.mul_left_cancel' hm.ne'
        (Nat.ModEq.add_left_cancel' (res u x) hh))
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using e
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

private theorem shift_avg {b : ℕ} [NeZero b] (t : ℕ) (f : ZMod P → ℝ) :
    (𝔼 u, f u) = 𝔼 u, 𝔼 j : Fin b, f (shift u t j) := by
  rw [expect_comm]
  have hh : ∀ j : Fin b, (𝔼 u : ZMod P, f (shift u t j)) = 𝔼 u, f u := by
    intro j
    exact Fintype.expect_equiv (Equiv.addRight ((j.val : ZMod P)*t)) _ _ (fun _ => rfl)
  simp only [hh,Fintype.expect_const]

theorem hit_avg {s x : ℕ} (hs : 0 < s) (hd : s*x ∣ P) :
    (𝔼 u : ZMod P, hit s u x) = 1/(s:ℝ) := by
  obtain ⟨t,ht⟩ := hd
  have : NeZero s := ⟨hs.ne'⟩
  let m := t*x
  have hm : m*s = P := by unfold m; rw [ht]; ring
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at hm; exact NeZero.ne P hm.symm)
  rw [shift_avg (b := s) t]
  have he : ∀ u : ZMod P, (𝔼 j : Fin s, hit s (shift u t j) x) = 1/(s:ℝ) := by
    intro u
    obtain ⟨e,h⟩ := grid (x := x) (t := t) (a := 1) hm' hm
      (by simp [m]) (by simp) u
    let g := fun i : Fin s => if i = 0 then (1:ℝ) else 0
    have he : ∀ j : Fin s, hit s (shift u t j) x = g (e j) := by
      intro j
      unfold hit g
      congr 1
      apply propext
      rw [Fin.ext_iff, h, Fin.val_zero, Nat.div_eq_zero_iff, or_iff_right hm'.ne']
      conv_lhs => rhs; rw [← hm, Nat.mul_comm]
      rw [Nat.mul_lt_mul_left hs]
    rw [Fintype.expect_equiv e _ g he, expect_eq_sum_div_card]
    simp [g]
  simp only [he,Fintype.expect_const]


/-- Height of the reduced ratio. We apply this with x ≤ y. -/
def den (x y : ℕ) := y / x.gcd y

theorem den_pos {x y : ℕ} (hy : 0 < y) : 0 < den x y :=
  Nat.div_pos (Nat.gcd_le_right x hy) (Nat.gcd_pos_of_pos_right x hy)

private theorem orbit {x y t : ℕ} (hy : 0 < y) (ht : t*y = P) (u : ZMod P) :
    ∃ (m : ℕ) (e : Equiv.Perm (Fin (den x y))), 0 < m ∧ m * den x y = P ∧
      ∀ j : Fin (den x y), (e j).val = res (shift u t j) x / m := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hy
  have hm : t*g*den x y = P := by
    rw [Nat.mul_assoc, den, Nat.mul_div_cancel' (Nat.gcd_dvd_right x y), ht]
  have hm' : 0 < t*g := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at hm; exact NeZero.ne P hm.symm)
  obtain ⟨e,he⟩ := grid (a:=x/g) (x:=x) (t:=t) hm' hm
    (by rw [Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)])
    (Nat.coprime_div_gcd_div_gcd hg).symm u
  exact ⟨_, e, hm',hm,he⟩

private theorem orbit_hit {x y t s : ℕ} (hs : 0 < s) (hy : 0 < y)
    (ht : t*y = P) (u : ZMod P) :
    (𝔼 j : Fin (den x y), hit s (shift u t j) x) ≤ 1/(s:ℝ) + 1/(den x y:ℝ) := by
  obtain ⟨m,e,hm,hP,he⟩ := orbit (x:=x) hy ht u
  let b := den x y
  let S := univ.filter (fun j : Fin b => s * res (shift u t j) x < P)
  have hcard : S.card ≤ b/s+1 := by
    apply le_trans _ (card_range (b/s+1)).le
    apply card_le_card_of_injOn (fun j => (e j).val) _ (Fin.val_injective.comp e.injective).injOn
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [mem_coe, mem_range, he]
    have hh : s * (res (shift u t j) x / m) < b := by
      apply (Nat.mul_lt_mul_left hm).mp
      have h := h.trans_eq hP.symm
      rw [Nat.mul_left_comm m]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) h
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact hh.le))
  rw [expect_eq_sum_div_card]
  simp only [hit, sum_boole, card_univ, Fintype.card_fin]
  have hb : 0 < (b : ℝ) := by exact_mod_cast (den_pos (x := x) hy)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  change (S.card:ℝ) / b ≤ 1/(s:ℝ) + 1/(b:ℝ)
  have hc : ((S.card : ℝ)) * s ≤ b + (s:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right s hcard).trans
      (by rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  field_simp
  linarith

private theorem orbit_line {x y t : ℕ} (hy : 0 < y)
    (ht : t*y = P) (u : ZMod P) :
    (𝔼 j : Fin (den x y), aligned (shift u t j) x y) ≤ 1/(den x y:ℝ) := by
  obtain ⟨m,e,_,_,he⟩ := orbit (x:=x) hy ht u
  let S := univ.filter (fun j : Fin (den x y) =>
    y * res (shift u t j) x = x * res (shift u t j) y)
  have h : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi := (mem_filter.mp hi).2
    have hj := (mem_filter.mp hj).2
    rw [shift_fixed ht] at hi hj
    apply e.injective
    apply Fin.ext
    rw [he, he, Nat.eq_of_mul_eq_mul_left hy (hi.trans hj.symm)]
  rw [expect_eq_sum_div_card]
  simp only [aligned, sum_boole, card_univ, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

private theorem joint_core {s y t b : ℕ} [NeZero b] (hs : 0 < s)
    (hd : s*y ∣ P) (ht : t*y=P) (f : ZMod P → ℝ) (v : ℝ)
    (hf : ∀ u, (𝔼 j : Fin b, f (shift u t j)) ≤ v) :
    (𝔼 u : ZMod P, f u * hit s u y) ≤ v * (1/(s:ℝ)) := by
  rw [shift_avg (b := b) t, ← hit_avg hs hd, mul_expect]
  apply expect_le_expect
  intro u _
  simp only [hit, shift_fixed ht, ← expect_mul]
  exact mul_le_mul_of_nonneg_right (hf u) (hit_nn s u y)

theorem joint_hit {s x y : ℕ} (hs : 0 < s) (hy : 0 < y) (hd : s*y ∣ P) :
    (𝔼 u : ZMod P, hit s u x * hit s u y) ≤
        (1/(s:ℝ) + 1/(den x y:ℝ)) * (1/(s:ℝ)) := by
  have : NeZero (den x y) := ⟨(den_pos hy).ne'⟩
  obtain ⟨t,ht⟩ := (dvd_trans (dvd_mul_left y s) hd)
  exact joint_core (b := den x y) hs hd (t:=t) (by rw [Nat.mul_comm,ht.symm])
    (fun u => hit s u x) _ (orbit_hit hs hy (by rw [Nat.mul_comm,ht.symm]))

theorem joint_line {s x y : ℕ} (hs : 0 < s) (hy : 0 < y) (hd : s*y ∣ P) :
    (𝔼 u : ZMod P, hit s u x * hit s u y * aligned u x y) ≤
        1/(den x y:ℝ) * (1/(s:ℝ)) := by
  have : NeZero (den x y) := ⟨(den_pos hy).ne'⟩
  obtain ⟨t,ht⟩ := (dvd_trans (dvd_mul_left y s) hd)
  apply le_trans _ (joint_core (b := den x y) hs hd (t:=t) (by rw [Nat.mul_comm,ht.symm])
    (fun u => aligned u x y) _ (orbit_line hy (by rw [Nat.mul_comm,ht.symm])))
  apply expect_le_expect
  intro u _
  unfold hit aligned
  split_ifs <;> norm_num

end
end Astra963.Grid

