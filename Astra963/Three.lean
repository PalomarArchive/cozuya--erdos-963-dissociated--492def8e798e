module

public import Astra963.NearSelect
public import Astra963.Real
public import Astra963.Upper

/-! The all-sizes bound for Erdős 963. This uses the same real-set
convention and the same extremal function as the asymptotic results. -/

@[expose] public section

namespace Astra963
open Finset

theorem strong_eight (d : ℕ) (S : Finset ℕ) (hp : ∀ x ∈ S, 0 < x)
    (hs : 8*2^d ≤ S.card) : Strong S (d+1) :=
  Near.positive d S hp hs

theorem three_in_space {V : Type*} [AddCommGroup V] [Module ℚ V] (S : Finset V) :
    ∃ T ⊆ S, T.card = Nat.log 2 S.card - 3 ∧ AddDissociated (T : Set V) := by
  by_cases hl : Nat.log 2 S.card ≤ 3
  · refine ⟨∅, empty_subset _, by simp [Nat.sub_eq_zero_of_le hl], ?_⟩
    intro s hs t ht _
    have h₁ : s ⊆ (∅ : Finset V) := hs
    have h₂ : t ⊆ (∅ : Finset V) := ht
    exact Finset.Subset.antisymm (h₁.trans (empty_subset t)) (h₂.trans (empty_subset s))
  obtain ⟨g,A,ha,hp,hg⟩ := nat_model S
  have hn : S.card ≠ 0 := by intro he; simp [he] at hl
  have hb := Nat.pow_log_le_self 2 hn
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 4 ≤ Nat.log 2 S.card by omega)
  have hc : 8*2^d ≤ A.card := by
    rw [hd,pow_add] at hb
    omega
  rw [show Nat.log 2 S.card - 3 = d+1 by omega]
  exact pull_back g hg (strong_eight d A hp hc)

/-- Every real input set, with no lower cutoff. -/
theorem erdos963_three_witness (S : Finset ℝ) :
    ∃ T ⊆ S, T.card = Nat.log 2 S.card - 3 ∧ AddDissociated (T : Set ℝ) :=
  three_in_space S

/-- Uniform additive error at every cardinality. -/
theorem erdos963_three (n : ℕ) : Nat.log 2 n ≤ f n + 3 := by
  have h : Nat.log 2 n - 3 ≤ f n := by
    apply le_f
    intro S hs
    subst n
    obtain ⟨T,ht,hc,hd⟩ := erdos963_three_witness S
    exact ⟨T,ht,hc.ge,hd⟩
  omega


private theorem pull_back_signs {S : Finset ℝ} {A : Finset ℕ} {k : ℕ}
    (g : ℝ →ₗ[ℚ] ℚ) (hg : ∀ z ∈ A, ∃ x ∈ S, |g x| = (z : ℚ))
    (hs : Strong A k) :
    ∃ T ⊆ S, T.card = k ∧ AddDissociated (T : Set ℝ) := by
  obtain ⟨a,ha,hd⟩ := hs
  choose x hx hx' using fun i => hg _ (ha i)
  have hi : Function.Injective x := by
    intro i j h
    have hq : (a i : ℚ) = a j := by rw [← hx' i,h,hx' j]
    exact hd.injective (by exact_mod_cast hq)
  refine ⟨univ.image x, ?_, by simp [card_image_of_injective _ hi], ?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hx i
  intro s hs t ht hst
  obtain ⟨U,rfl⟩ := subset_univ_image_iff.mp (show s ⊆ univ.image x from hs)
  obtain ⟨W,rfl⟩ := subset_univ_image_iff.mp (show t ⊆ univ.image x from ht)
  have h : (∑ v ∈ U.image x, v) = ∑ v ∈ W.image x, v := hst
  rw [sum_image hi.injOn,sum_image hi.injOn] at h
  let sgn (i) : ℤ := if g (x i) < 0 then -1 else 1
  let w (D : Finset (Fin k)) (i) := if i ∈ D then sgn i else 0
  have he (i) : (sgn i:ℚ) * a i = g (x i) := by
    rw [← hx' i]
    unfold sgn
    split
    next hi => simp [abs_of_neg hi]
    next hi => simp [abs_of_nonneg (le_of_not_gt hi)]
  have hw (D) : ((∑ i, w D i * (a i:ℤ) : ℤ) : ℚ) = g (∑ i ∈ D, x i) := by
    simp [w,ite_mul,he,map_sum]
  have hz : w U - w W = 0 := by
    apply hd
    · intro i
      simp only [Pi.sub_apply,w,sgn]
      split_ifs <;> norm_num
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_zero]
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,Int.cast_sub,hw,h,sub_self]
  have huw : U = W := by
    ext i
    have hh := congrFun (sub_eq_zero.mp hz) i
    by_cases hu : i ∈ U <;> by_cases hw' : i ∈ W <;> simp [w,hu,hw',sgn] at hh ⊢ <;>
      split at hh <;> norm_num at hh
  exact congrArg (Finset.image x) huw

/-- The stronger positive-real version underlying the all-sizes theorem. -/
theorem erdos963_positive (d : ℕ) (S : Finset ℝ) (hp : ∀ x ∈ S, 0 < x)
    (hs : 8*2^d ≤ S.card) :
    ∃ T ⊆ S, T.card = d+1 ∧ AddDissociated (T : Set ℝ) := by
  have hdis : Disjoint S (S.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    linarith [hp _ hx,hp _ hy]
  obtain ⟨g,A,ha,hA,hg⟩ := nat_model (S ∪ S.image Neg.neg)
  rw [card_union_of_disjoint hdis,card_image_of_injective _ neg_injective] at ha
  apply pull_back_signs g _ (strong_eight d A hA (by omega))
  intro z hz
  obtain ⟨x,hx,he⟩ := hg z hz
  rcases mem_union.mp hx with hx|hx
  · exact ⟨x,hx,by rw [he,abs_of_nonneg (Nat.cast_nonneg _)]⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact ⟨y,hy,by rw [← abs_neg,← map_neg,he,abs_of_nonneg (Nat.cast_nonneg _)]⟩


end Astra963

#print axioms Astra963.strong_eight
#print axioms Astra963.three_in_space
#print axioms Astra963.erdos963_three_witness
#print axioms Astra963.erdos963_three
#print axioms Astra963.erdos963_positive
