module

public import Astra963.Base

/-! Elementary selection results for problem 963. -/

@[expose] public section

open Finset
namespace Astra963

/-- There are h members with distinct subset sums. -/
def Strong (S : Finset ℕ) (h : ℕ) : Prop :=
  ∃ a : Fin h → ℕ, (∀ i, a i ∈ S) ∧ SignedDistinct a

/-- Affine dissociation excludes nonzero balanced signed relations. -/
def Aff {ι : Type*} [Fintype ι] (a : ι → ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i) = 0 →
    (∑ i, e i * (a i : ℤ)) = 0 → e = 0

theorem strong_of_family {S : Finset ℕ} {h : ℕ} {ι : Type*} [Fintype ι]
    (c : Fintype.card ι = h) (a : ι → ℕ) (ha : ∀ i, a i ∈ S)
    (hs : SignedDistinct a) : Strong S h := by
  let f := Fintype.equivFinOfCardEq c
  refine ⟨fun i => a (f.symm i), fun i => ha _, ?_⟩
  intro e he hrel
  have hg : (∑ i, e (f i) * (a i : ℤ)) = 0 := by
    rw [← hrel]
    exact Fintype.sum_equiv f _ _ (by simp)
  have hz := hs (fun i => e (f i)) (fun i => he _) hg
  ext i
  simpa using congrFun hz (f.symm i)

theorem strong_mono {S T : Finset ℕ} {h : ℕ} (hST : S ⊆ T)
    (hs : Strong S h) : Strong T h := by
  obtain ⟨a, ha, hd⟩ := hs
  exact ⟨a, fun i => hST (ha i), hd⟩

theorem strong_zero (S : Finset ℕ) : Strong S 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun _ _ _ => Subsingleton.elim _ _⟩

lemma tail_rel {t : ℕ} (e : Fin (t+1) → ℤ) (x : ℕ) (a : Fin t → ℕ)
    (h : (∑ i, e i * (((Fin.cons x a : Fin (t+1) → ℕ) i : ℕ) : ℤ)) = 0) :
    e 0 * (x : ℤ) + (∑ i : Fin t, e i.succ * (a i : ℤ)) = 0 := by
  simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using h

lemma zero_of_tail {t : ℕ} {e : Fin (t+1) → ℤ}
    (h0 : e 0 = 0) (h1 : (fun i : Fin t => e i.succ) = 0) : e = 0 := by
  ext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrFun h1 i

private theorem binary_lift {t : ℕ} {a : Fin t → ℕ} (ha : Aff a) (b : ℕ) :
    Aff (fun i => 2 * a i + b) := by
  intro e he hb h
  apply ha e he hb
  have h' : 2 * (∑ i, e i * (a i : ℤ)) + (∑ i, e i) * (b : ℤ) = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    convert h using 2
    dsimp
    ring
  rw [hb] at h'
  omega

private theorem binary_step {t : ℕ} {a : Fin t → ℕ} (ha : Aff a)
    (b x : ℕ) (hb : b ≤ 1) (hx : x % 2 ≠ b) :
    Aff (Fin.cons x (fun i => 2 * a i + b)) := by
  intro e he hbal hrel
  rw [Fin.sum_univ_succ] at hbal
  have h := tail_rel e x (fun i => 2 * a i + b) hrel
  have h' : (∑ i : Fin t, e i.succ * ((2 * a i + b : ℕ) : ℤ)) =
      2 * (∑ i : Fin t, e i.succ * (a i : ℤ)) + (∑ i : Fin t, e i.succ) * (b : ℤ) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  rw [h'] at h
  have he0 := abs_le.mp (he 0)
  have h0 : e 0 = 0 := by
    rcases show e 0 = -1 ∨ e 0 = 0 ∨ e 0 = 1 by omega with h1 | h1 | h1
    · have hh : (∑ i : Fin t, e i.succ) = 1 := by omega
      rw [h1, hh] at h
      omega
    · exact h1
    · have hh : (∑ i : Fin t, e i.succ) = -1 := by omega
      rw [h1, hh] at h
      omega
  have htail : (∑ i : Fin t, e i.succ) = 0 := by omega
  rw [h0, htail] at h
  exact zero_of_tail h0 (ha (fun i => e i.succ) (fun i => he _) htail (by omega))

private theorem parity_split (S : Finset ℕ) :
    ∃ b : ℕ, b ≤ 1 ∧ S.card ≤ 2 * (S.filter (fun i => i % 2 = b)).card := by
  have he := card_filter_add_card_filter_not (s := S) (fun i => i % 2 = 0)
  have h1 : S.filter (fun i => ¬i % 2 = 0) = S.filter (fun i => i % 2 = 1) := by
    ext i
    simp only [mem_filter, and_congr_right_iff]
    intro _
    omega
  rw [h1] at he
  by_cases h : S.card ≤ 2 * (S.filter (fun i => i % 2 = 0)).card
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, by omega⟩

private theorem aff_aux (n : ℕ) (S : Finset ℕ) (t : ℕ)
    (hs : ∀ i ∈ S, i ≤ n) (hc : 2 ^ t ≤ S.card) :
    ∃ a : Fin t → ℕ, (∀ i, a i ∈ S) ∧ Aff a := by
  induction n generalizing S t with
  | zero =>
    have hs' : S ⊆ {0} := by
      intro i hi
      simp [Nat.eq_zero_of_le_zero (hs _ hi)]
    have hh := card_le_card hs'
    simp only [card_singleton] at hh
    cases t with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _⟩
    | succ t =>
      rw [pow_succ] at hc
      have hp : 0 < 2^t := by positivity
      omega
  | succ n ih =>
    obtain ⟨b,hb,hc'⟩ := parity_split S
    let H := S.filter (fun i => i % 2 = b)
    let Y := H.image (fun i => i / 2)
    have hy : Y.card = H.card := by
      apply card_image_of_injOn
      intro x hx y hy he
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      dsimp at he
      omega
    have hys : ∀ i ∈ Y, i ≤ n := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have hh := hs _ (mem_filter.mp hx).1
      omega
    have hm : ∀ i ∈ Y, 2*i+b ∈ S := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      rwa [show 2 * (x/2) + b = x by omega]
    by_cases hall : ∀ x ∈ S, x % 2 = b
    · have hH : H = S := filter_true_of_mem hall
      obtain ⟨a,ha,had⟩ := ih Y t hys (by rwa [hy, hH])
      exact ⟨_, fun i => hm _ (ha i), binary_lift had b⟩
    · push Not at hall
      obtain ⟨x,hx,hxb⟩ := hall
      cases t with
      | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _⟩
      | succ t =>
        rw [pow_succ] at hc
        change S.card ≤ 2 * H.card at hc'
        obtain ⟨a,ha,had⟩ := ih Y t hys (by omega)
        refine ⟨_, ?_, binary_step had b x hb hxb⟩
        intro i
        cases i using Fin.cases with
        | zero => simpa using hx
        | succ i => simpa using hm _ (ha i)

theorem aff_of_card (S : Finset ℕ) (t : ℕ) (hc : 2 ^ t ≤ S.card) :
    ∃ a : Fin t → ℕ, (∀ i, a i ∈ S) ∧ Aff a := by
  have hn : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hc)
  exact aff_aux (S.max' hn) S t (fun _ h => le_max' _ _ h) hc


/-- A uniform bound for a signed sum. -/
theorem scaled_bound {t : ℕ} (e f : Fin t → ℤ) (he : ∀ i, |e i| ≤ 1)
    (w U : ℤ) (hw : 0 ≤ w) (hf : ∀ i, w * |f i| ≤ U) :
    w * |∑ i, e i * f i| ≤ (t : ℤ) * U := by
  calc
    w * |∑ i, e i * f i| ≤ w * ∑ i, |e i * f i| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hw
    _ ≤ ∑ _i : Fin t, U := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      refine le_trans (mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)) hw) ?_
      simpa using hf i
    _ = _ := by simp

theorem signed_cons {t : ℕ} {a : Fin t → ℕ} (ha : SignedDistinct a) (x : ℕ)
    (hx : ∀ e : Fin t → ℤ, (∀ i, |e i| ≤ 1) →
        |∑ i, e i * (a i : ℤ)| ≠ (x : ℤ)) :
    SignedDistinct (Fin.cons x a) := by
  intro e he hrel
  have h := tail_rel e x a hrel
  have h0 : e 0 = 0 := by
    by_contra h0
    have h1 : |e 0| = 1 := by
      have := abs_pos.mpr h0
      have := he 0
      omega
    apply hx (fun i => e i.succ) (fun i => he _)
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h), abs_neg, abs_mul, h1]
    simp
  rw [h0, zero_mul, zero_add] at h
  exact zero_of_tail h0 (ha _ (fun i => he i.succ) h)

theorem strong_large {S T : Finset ℕ} {t x : ℕ} (ha : Strong T t)
    (hST : T ⊆ S) (hx : x ∈ S) (hx0 : 0 < x)
    (hsmall : ∀ y ∈ T, (t+1) * y ≤ x) : Strong S (t+1) := by
  obtain ⟨a,ha,hd⟩ := ha
  have hg : SignedDistinct (Fin.cons x a) := by
    apply signed_cons hd
    intro e he heq
    have hh := scaled_bound e (fun i => (a i : ℤ)) he ((t:ℤ)+1) x
      (by positivity) (fun i => by
        simp only [abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast hsmall _ (ha i))
    rw [heq, add_mul, one_mul] at hh
    omega
  refine ⟨_, ?_, hg⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa using hx
  | succ i => simpa using hST (ha i)

private def span3 {t : ℕ} (a : Fin t → ℕ) : Finset ℕ :=
  Finset.univ.image (fun e : Fin t → Fin 3 =>
    (∑ i, ((e i).val - (1 : ℤ)) * (a i : ℤ)).natAbs)

private theorem in_span3 {t : ℕ} (a : Fin t → ℕ) (e : Fin t → ℤ)
    (he : ∀ i, |e i| ≤ 1) :
    (∑ i, e i * (a i : ℤ)).natAbs ∈ span3 a := by
  let d : Fin t → Fin 3 := fun i =>
    ⟨(e i + 1).toNat, by have := abs_le.mp (he i); omega⟩
  have hd : ∀ i, (d i).val - (1 : ℤ) = e i := by
    intro i
    dsimp [d]
    have := abs_le.mp (he i)
    omega
  exact mem_image.mpr ⟨d, mem_univ _, by simp only [hd]⟩

/-- An elementary bound to start the induction across all scales. -/
theorem strong_crude (S : Finset ℕ) (t : ℕ) (hs : 3^t < S.card) : Strong S t := by
  induction t with
  | zero => exact strong_zero _
  | succ t ih =>
    have hc : 3^t < S.card := by rw [pow_succ] at hs; omega
    obtain ⟨a,ha,hd⟩ := ih hc
    have ho : ¬ S ⊆ span3 a := by
      intro h
      have hu : (span3 a).card ≤ 3^t := by
        unfold span3
        refine le_trans card_image_le ?_
        simp
      exact (not_le.mpr hc) ((card_le_card h).trans hu)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp ho
    have hg : SignedDistinct (Fin.cons x a) := by
      apply signed_cons hd
      intro e he hh
      apply hx'
      have h : (∑ i, e i * (a i : ℤ)).natAbs = x := by
        apply Int.ofNat_inj.mp
        simpa only [Int.natCast_natAbs] using hh
      rw [← h]
      exact in_span3 a e he
    refine ⟨_, ?_, hg⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using ha i

end Astra963

