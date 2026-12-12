module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-! Affine and ordinary selections on signed integers.
We use the five-element test on a sorted list to start the binary induction. -/

@[expose] public section

namespace Astra963.Near
open Finset

variable {ι : Type*} [Fintype ι]

def Free (a : ι → ℤ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i * a i) = 0 → e = 0

def Balanced (a : ι → ℤ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i) = 0 →
    (∑ i, e i * a i) = 0 → e = 0

def Has (S : Finset ℤ) (t : ℕ) := ∃ a : Fin t → ℤ, (∀ i, a i ∈ S) ∧ Free a

def HasAff (S : Finset ℤ) (t : ℕ) := ∃ a : Fin t → ℤ, (∀ i, a i ∈ S) ∧ Balanced a

lemma digit {z : ℤ} (h : |z| ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by
  have := abs_le.mp h
  omega

def Clash (a b c d e : ℤ) : Prop :=
  a+d = b+c ∨ a+e = b+c ∨ a+e = b+d ∨ a+e = c+d ∨ b+e = c+d

set_option maxHeartbeats 4000000 in
private lemma clash_aux {a b c d e : ℤ} (h₁ : a < b) (h₂ : b < c)
    (h₃ : c < d) (h₄ : d < e)
    {i j k l m : ℤ} (hi : |i| ≤ 1) (hj : |j| ≤ 1) (hk : |k| ≤ 1)
    (hl : |l| ≤ 1) (hm : |m| ≤ 1) (h : i + (j + (k + (l + m))) = 0)
    (h' : i*a + (j*b + (k*c + (l*d + m*e))) = 0)
    (hh : ¬(i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 0)) : Clash a b c d e := by
  unfold Clash
  rcases digit hi with rfl|rfl|rfl <;> rcases digit hj with rfl|rfl|rfl <;>
    rcases digit hk with rfl|rfl|rfl <;> rcases digit hl with rfl|rfl|rfl <;>
    rcases digit hm with rfl|rfl|rfl <;> omega

lemma clash (S : Finset ℤ) (hn : ¬ HasAff S 5) {a b c d e : ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (h₁ : a < b) (h₂ : b < c) (h₃ : c < d) (h₄ : d < e) : Clash a b c d e := by
  by_contra hh
  apply hn
  refine ⟨![a,b,c,d,e], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [ha,hb,hc,hd,he]
  intro f hf hz hr
  simp [Fin.sum_univ_succ] at hz hr
  have h0 : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 := by
    by_contra hg
    exact hh (clash_aux h₁ h₂ h₃ h₄ (hf 0) (hf 1) (hf 2) (hf 3) (hf 4) hz hr hg)
  ext i
  fin_cases i <;> simp [h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2]
end Astra963.Near
