module

public import Mathlib.Tactic.Ring
public import Astra963.NearEight

/-! The binary induction. An affine selection on one side extends
across the first varying binary digit, since its coefficient sum is zero. -/

@[expose] public section

namespace Astra963.Near
open Finset

lemma lift_bal {t : ℕ} {a : Fin t → ℤ} (h : Balanced a) (b : ℤ) :
    Balanced (fun i => 2*a i+b) := by
  intro e he hz hr
  apply h e he hz
  have hh : (∑ i, e i * (2*a i+b)) =
      2 * ∑ i, e i * a i + (∑ i, e i)*b := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hh, hz] at hr
  rw [zero_mul] at hr
  omega

lemma ext_bal {t : ℕ} {a : Fin t → ℤ} (h : Balanced a) (b x : ℤ)
    (hx : x % 2 ≠ b % 2) :
    Balanced (Fin.cons x (fun i => 2*a i + b)) := by
  intro e he hz hr
  rw [Fin.sum_univ_succ] at hz hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  let f := fun i : Fin t => e i.succ
  have hh : (∑ i, f i * (2*a i+b)) =
      2 * ∑ i, f i * a i + (∑ i, f i)*b := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change e 0 + ∑ i, f i = 0 at hz
  change e 0 * x + (∑ i, f i * (2*a i+b)) = 0 at hr
  rw [hh, show (∑ i, f i) = -e 0 by omega] at hr
  have he0 : e 0 = 0 := by
    rcases digit (he 0) with hi|hi|hi
    · rw [hi, neg_one_mul, neg_neg, one_mul] at hr
      omega
    · exact hi
    rw [hi,one_mul, neg_one_mul] at hr
    omega
  rw [he0, neg_zero, zero_mul, zero_mul] at hr
  have hf := h f (fun i => he i.succ) (by omega) (by omega)
  funext i
  cases i using Fin.cases with
  | zero => exact he0
  | succ i => exact congrFun hf i

private theorem parity_split (S : Finset ℤ) :
    ∃ b : ℤ, b % 2 = b ∧ S.card ≤ 2*(S.filter (fun i => i%2=b)).card := by
  have h := card_filter_add_card_filter_not (s:=S) (fun i => i%2=0)
  have h' : S.filter (fun i => ¬i%2=0) = S.filter (fun i => i%2=1) := by
    clear h
    ext i
    simp only [mem_filter, and_congr_right_iff]
    intro _
    omega
  rw [h'] at h
  by_cases hh : S.card ≤ 2 * (S.filter (fun i => i%2=0)).card
  · exact ⟨0, by decide, hh⟩
  exact ⟨1, by decide, by omega⟩

theorem aff_more {m t : ℕ} (hm : 1 ≤ m)
    (ih : ∀ Y : Finset ℤ, m < Y.card → HasAff Y t)
    (S : Finset ℤ) (hs : 2*m < S.card) : HasAff S (t+1) := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  suffices ∀ n : ℕ, ∀ T : Finset ℤ, 2*m < T.card →
      (∀ x ∈ T, ∀ y ∈ T, x-y ≤ n) → HasAff T (t+1) by
    apply this (S.max' hne - S.min' hne).toNat S hs
    intro x hx y hy
    have := S.le_max' x hx
    have := S.min'_le y hy
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n step =>
    intro T ht hspan
    obtain ⟨b,hb,hc⟩ := parity_split T
    let H := T.filter (fun i => i%2=b)
    let Y := H.image (fun i => i/2)
    have hy : Y.card = H.card := by
      apply card_image_of_injOn
      intro x hx y hy he
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      dsimp at he
      omega
    have hup : ∀ y ∈ Y, 2*y+b ∈ T := by
      intro y hy'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
      obtain ⟨he,hb'⟩ := mem_filter.mp hx
      rwa [show 2*(x/2)+b = x by omega]
    by_cases hall : ∀ x ∈ T, x%2=b
    · have hh : H = T := filter_true_of_mem hall
      have hpos : 0 < n := by
        by_contra! hz
        have hsmall : T.card ≤ 1 := by
          apply card_le_one.mpr
          intro x hx y hy
          have := hspan x hx y hy
          have := hspan y hy x hx
          omega
        omega
      have hY : 2*m < Y.card := by rwa [hy,hh]
      have hspan' : ∀ x ∈ Y, ∀ y ∈ Y, x-y ≤ ((n/2:ℕ):ℤ) := by
        intro x hx y hy'
        have := hspan _ (hup _ hx) _ (hup _ hy')
        omega
      obtain ⟨a,ha,hd⟩ := step (n/2) (by omega) Y hY hspan'
      exact ⟨_,fun i => hup _ (ha i), lift_bal hd b⟩
    push Not at hall
    obtain ⟨x,hx,hxb⟩ := hall
    change T.card ≤ 2 * H.card at hc
    obtain ⟨a,ha,hd⟩ := ih Y (by omega)
    refine ⟨_,?_,ext_bal hd b x (by rwa [hb])⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hup _ (ha i)

theorem aff_basic (t : ℕ) (S : Finset ℤ) (hs : 2^t < S.card) :
    HasAff S (t+2) := by
  induction t generalizing S with
  | zero =>
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < S.card by simpa using hs)
    refine ⟨![x,y],?_,?_⟩
    · intro i
      fin_cases i <;> simp [hx,hy]
    intro e he hz hr
    simp [Fin.sum_univ_succ] at hz hr
    have hx' : e 0 = 0 := by
      have hh : e 0 * (x-y) = 0 := by
        rw [show e 1 = -e 0 by omega] at hr
        linear_combination hr
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hxy)
    have hy' : e 1 = 0 := by omega
    funext i
    fin_cases i <;> simp [hx',hy']
  | succ t ih =>
    rw [pow_succ] at hs
    exact aff_more (m:=2^t) (by exact Nat.succ_le_of_lt (by positivity)) ih S (by omega)

theorem aff_eight_pow (t : ℕ) (S : Finset ℤ) (hs : 7*2^t < S.card) :
    HasAff S (t+5) := by
  induction t generalizing S with
  | zero => exact aff_eight S (by norm_num at hs; omega)
  | succ t ih =>
    rw [pow_succ] at hs
    exact aff_more (m:=7*2^t) (by exact Nat.succ_le_of_lt (by positivity)) ih S (by omega)

end Astra963.Near
