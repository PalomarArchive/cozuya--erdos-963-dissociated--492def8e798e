module

public import Astra963.Imports

/-! Signed and balanced ternary relations. These are the two usual
indexed formulations of dissociation used for problems 1 and 963. -/

@[expose] public section

namespace Astra963
open Finset

variable {ι : Type*} [Fintype ι]

def SignedDistinct (v : ι → ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → ∑ i, e i * (v i : ℤ) = 0 → e = 0

def BalancedModular (q : ℕ) (v : ι → ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i) = 0 →
    (q : ℤ) ∣ ∑ i, e i * (v i : ℤ) → e = 0

theorem SignedDistinct.sum_injective {v : ι → ℕ} (hv : SignedDistinct v)
    {A B : Finset ι} (h : A.sum v = B.sum v) : A = B := by
  classical
  let s (C : Finset ι) (i : ι) : ℤ := if i ∈ C then 1 else 0
  have hs (C : Finset ι) : ∑ i, s C i * (v i : ℤ) = C.sum v := by
    simp [s, ite_mul]
  have hz : s A - s B = 0 := by
    apply hv
    · intro i
      simp only [Pi.sub_apply,s]
      split_ifs <;> norm_num
    · simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, hs, h, sub_self]
  have he := sub_eq_zero.mp hz
  ext i
  have hi := congrFun he i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [s, ha, hb] at hi ⊢

theorem SignedDistinct.injective {v : ι → ℕ} (hv : SignedDistinct v) :
    Function.Injective v := by
  intro i j hij
  exact singleton_injective (hv.sum_injective (by simpa using hij))

end Astra963
