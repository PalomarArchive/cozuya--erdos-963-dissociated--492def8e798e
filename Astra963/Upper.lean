module

public import Astra963.Imports

/-!
The upper estimate for the extremal function.  We include a proof of the
classical variance argument to make the asymptotic comparison self-contained.
-/

@[expose] public section

open Finset
namespace Astra963

/-- The extremal function in Erdős 963, as in Formal Conjectures. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ S : Finset ℝ, S.card = n →
    ∃ T ⊆ S, k ≤ T.card ∧ AddDissociated (T : Set ℝ)}

theorem le_f {n k : ℕ} (h : ∀ S : Finset ℝ, S.card = n →
    ∃ T ⊆ S, k ≤ T.card ∧ AddDissociated (T : Set ℝ)) : k ≤ f n := by
  unfold f
  refine le_csSup ⟨n, ?_⟩ h
  intro j hj
  obtain ⟨S,hs⟩ := Infinite.exists_subset_card_eq ℝ n
  obtain ⟨T,ht,hj',_⟩ := hj S hs
  exact hj'.trans ((card_le_card ht).trans hs.le)

/-- Among N distinct integers the smallest variance is attained on an interval. -/
theorem moment_lower (S : Finset ℕ) (c : ℤ) :
    (S.card:ℤ)^3 - S.card ≤ 3 * ∑ x ∈ S, (2*(x:ℤ)-c)^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : S.card ≤ 1
    · have h : 0 ≤ ∑ x ∈ S, (2*(x:ℤ)-c)^2 := sum_nonneg fun _ _ => sq_nonneg _
      rcases show S.card = 0 ∨ S.card = 1 by omega with hh | hh <;>
        rw [hh] <;> norm_num <;> omega
    have hS : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' hS
    let b := S.max' hS
    have ha : a ∈ S := S.min'_mem hS
    have hb : b ∈ S := S.max'_mem hS
    have hd : S.card ≤ b+1-a := by
      rw [← Nat.card_Icc]
      exact card_le_card fun x hx => mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
    have hab : a < b := by omega
    have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.ne',hb⟩
    let T := (S.erase a).erase b
    have hT : T ⊂ S := by
      refine ⟨(erase_subset _ _).trans (erase_subset _ _), fun h => ?_⟩
      exact notMem_erase _ _ (h hb)
    have ht : (T.card : ℤ) = (S.card : ℤ) - 2 := by
      unfold T
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega
    have hi := ih T hT
    rw [ht] at hi
    have hd' : ((S.card:ℤ)-1)^2 ≤ ((b:ℤ)-a)^2 := by
      have hs : (S.card:ℤ)-1 ≤ (b:ℤ)-a := by omega
      gcongr
      omega
    rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ hb']
    change _ ≤ 3 * ((∑ x ∈ T, (2*(x:ℤ)-c)^2) + (2*(b:ℤ)-c)^2 + (2*(a:ℤ)-c)^2)
    linarith only [hi, hd', sq_nonneg ((a:ℤ)+b-c)]

private theorem signed_variance (A : Finset ℕ) :
    (∑ T ∈ A.powerset, (2*(∑ x ∈ T, (x:ℤ))-(∑ x ∈ A, (x:ℤ)))^2) =
    2^A.card * ∑ x ∈ A, (x:ℤ)^2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    have he : ∀ T ∈ A.powerset,
        (2*(∑ x ∈ T, (x:ℤ))-(∑ x ∈ insert a A, (x:ℤ)))^2 +
        (2*(∑ x ∈ insert a T, (x:ℤ))-(∑ x ∈ insert a A, (x:ℤ)))^2 =
        2 * (2*(∑ x ∈ T, (x:ℤ))-(∑ x ∈ A, (x:ℤ)))^2 + 2*(a:ℤ)^2 := by
      intro T ht
      have ht' : a ∉ T := fun hx => ha (mem_powerset.mp ht hx)
      rw [sum_insert ha, sum_insert ht']
      ring
    rw [sum_congr rfl he, sum_add_distrib, ← mul_sum, ih, sum_const, nsmul_eq_mul,
      card_powerset, card_insert_of_notMem ha, sum_insert ha]
    push_cast
    ring


/-- Classical lower bound on the second moment for distinct subset sums. -/
theorem subset_sum_variance (A : Finset ℕ) (ha : Set.InjOn (fun T : Finset ℕ => ∑ x ∈ T, x) ↑A.powerset) :
    2^(2*A.card) ≤ 3 * (∑ x ∈ A, x^2) + 1 := by
  let s := fun T : Finset ℕ => ∑ x ∈ T, x
  have hi : Set.InjOn s ↑A.powerset := ha
  have hv := moment_lower (A.powerset.image s) (∑ x ∈ A, (x:ℤ))
  rw [card_image_of_injOn hi, card_powerset, sum_image hi] at hv
  unfold s at hv
  push_cast at hv
  rw [signed_variance] at hv
  have hc : (2:ℤ)^(2*A.card) ≤ 3 * (∑ x ∈ A, (x:ℤ)^2) + 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^A.card by positivity)
    rw [mul_comm 2 A.card, pow_mul]
    linarith only [hv]
  exact_mod_cast hc

theorem interval_variance {n : ℕ} (T : Finset ℝ)
    (ht : T ⊆ (range n).image (Nat.cast : ℕ → ℝ))
    (hd : AddDissociated (T : Set ℝ)) :
    2^(2*T.card) ≤ 3 * (T.card * n^2) + 1 := by
  obtain ⟨A,hA,rfl⟩ := subset_image_iff.mp ht
  have hi : Function.Injective (Nat.cast : ℕ → ℝ) := Nat.cast_injective
  have hd' : Set.InjOn (fun T : Finset ℕ => ∑ x ∈ T, x) ↑A.powerset := by
    intro U hu W hw h
    have hs : (∑ x ∈ U, x) = ∑ x ∈ W, x := h
    have he : (∑ x ∈ U.image (Nat.cast : ℕ → ℝ), x) =
        ∑ x ∈ W.image (Nat.cast : ℕ → ℝ), x := by
      rw [sum_image hi.injOn, sum_image hi.injOn]
      simpa only [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hs
    exact Finset.image_injective hi (hd (image_subset_image (mem_powerset.mp hu))
      (image_subset_image (mem_powerset.mp hw)) he)
  have hb : (∑ x ∈ A, x^2) ≤ A.card * n^2 := by
    calc
      _ ≤ ∑ _x ∈ A, n^2 := sum_le_sum fun x hx => Nat.pow_le_pow_left
        (mem_range.mp (hA hx)).le _
      _ = _ := by simp
  rw [card_image_of_injective _ hi]
  exact (subset_sum_variance A hd').trans (by omega)

theorem f_variance (n : ℕ) :
    2^(2*f n) ≤ 3 * (f n * n^2) + 1 := by
  let A := (range n).image (Nat.cast : ℕ → ℝ)
  have hn : A.card = n := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have h : ∀ S : Finset ℝ, S.card = n →
      ∃ T ⊆ S, f n ≤ T.card ∧ AddDissociated (T : Set ℝ) := by
    let W := {k : ℕ | ∀ S : Finset ℝ, S.card = n →
      ∃ T ⊆ S, k ≤ T.card ∧ AddDissociated (T : Set ℝ)}
    change sSup W ∈ W
    apply Nat.sSup_mem
    · exact ⟨0,fun _ _ => ⟨∅,empty_subset _,by simp,by simp⟩⟩
    · refine ⟨n,?_⟩
      intro j hj
      obtain ⟨T,ht,hj',_⟩ := hj A hn
      exact hj'.trans ((card_le_card ht).trans hn.le)
  obtain ⟨T,ht,hc,hd⟩ := h A hn
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq hc
  have hv := interval_variance W (hw.trans ht) (hd.subset hw)
  simpa only [he] using hv


theorem f_upper {n : ℕ} (hn : 2 ≤ n) :
    2*f n ≤ 2*Nat.log 2 n + Nat.log 2 (Nat.log 2 n) + 8 := by
  let k := f n
  let L := Nat.log 2 n
  have hl : 0 < L := Nat.log_pos (by decide) hn
  have hs : 2^(2*k) ≤ 4 * (k+1) * n^2 := by
    have hp : 1 ≤ n^2 := one_le_pow₀ (by omega)
    have h := f_variance n
    change 2^(2*k) ≤ 3*(k*n^2)+1 at h
    nlinarith
  have step (i : ℕ) (hi : k+1 ≤ 2^i) : 2*k ≤ i+2*L+4 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ _ := hs
      _ ≤ 2^2 * 2^i * (2^(L+1))^2 := by
        gcongr
        · decide
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
      _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  have hk := step k Nat.lt_two_pow_self
  have hh : k+1 ≤ 2^(Nat.log 2 L + 4) := by
    rw [pow_add]
    have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
    rw [pow_succ] at hp
    omega
  have := step _ hh
  change 2*k ≤ 2*L + Nat.log 2 L + 8
  omega

end Astra963

