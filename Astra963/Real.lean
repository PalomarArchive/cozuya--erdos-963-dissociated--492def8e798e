module

public import Astra963.Scales

/-!
Reduction of an arbitrary finite input to a positive integer input.
The proof works in every vector space over the rationals.
-/

@[expose] public section

open Finset Filter
namespace Astra963

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem avoid (S : Finset V) (hS : ∀ x ∈ S, x ≠ 0) :
    ∃ f : V →ₗ[ℚ] ℚ, ∀ x ∈ S, f x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨f,hf⟩ := ih (fun y hy => hS _ (mem_insert_of_mem hy))
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℚ (hS x (mem_insert_self _ _))
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset
      ((insert x S).image (fun y => -f y / g y))
    refine ⟨f + a • g, ?_⟩
    intro y hy
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    intro h
    by_cases hgy : g y = 0
    · rcases mem_insert.mp hy with rfl | hys
      · exact hg hgy
      · exact hf _ hys (by simpa [hgy] using h)
    · exact ha (mem_image.mpr ⟨y,hy,(div_eq_iff hgy).mpr (by linarith)⟩)

private theorem separate_on (S : Finset V) :
    ∃ f : V →ₗ[ℚ] ℚ, Set.InjOn f ↑S := by
  classical
  let D := ((S ×ˢ S).image (fun p => p.1 - p.2)).erase 0
  obtain ⟨f,hf⟩ := avoid D (fun _ h => (mem_erase.mp h).1)
  refine ⟨f, ?_⟩
  intro x hx y hy h
  by_contra hne
  have hd : x-y ∈ D := mem_erase.mpr ⟨sub_ne_zero.mpr hne,
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  exact hf _ hd (by rw [map_sub, h, sub_self])

private theorem integers (S : Finset V) :
    ∃ (f : V →ₗ[ℚ] ℚ) (A : Finset ℤ), A.card = S.card ∧
      ∀ z ∈ A, ∃ x ∈ S, f x = (z : ℚ) := by
  classical
  obtain ⟨g,hg⟩ := separate_on S
  let D := ∏ x ∈ S, (g x).den
  have hD : 0 < D := prod_pos (fun x _ => Rat.den_pos _)
  let f : V →ₗ[ℚ] ℚ := (D:ℚ) • g
  have hf : ∀ x ∈ S, ∃ z : ℤ, f x = (z:ℚ) := by
    intro x hx
    obtain ⟨a,ha⟩ := dvd_prod_of_mem (fun x => (g x).den) hx
    refine ⟨(g x).num * (a:ℤ),?_⟩
    change (D:ℚ) * g x = _
    change D = (g x).den * a at ha
    rw [ha]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose! z hz using hf
  have hin : Set.InjOn z ↑S := by
    intro x hx y hy h
    have h' : f x = f y := by rw [hz _ hx,h,hz _ hy]
    exact hg hx hy (mul_left_cancel₀ (by positivity : (D:ℚ) ≠ 0) h')
  refine ⟨f, S.image z, card_image_of_injOn hin, ?_⟩
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact ⟨x,hx,hz _ hx⟩

private theorem one_sign (S : Finset V) :
    ∃ (f : V →ₗ[ℚ] ℚ) (A : Finset ℤ), S.card ≤ 2*A.card + 1 ∧
      (∀ z ∈ A, 0 < z) ∧ ∀ z ∈ A, ∃ x ∈ S, f x = (z : ℚ) := by
  obtain ⟨f,X,hX,hf⟩ := integers S
  let Y := X.erase 0
  let P := Y.filter (fun x => 0 < x)
  let N := Y.filter (fun x => ¬0 < x)
  have hy : X.card ≤ Y.card + 1 := by
    by_cases h : 0 ∈ X
    · exact le_of_eq (card_erase_add_one h).symm
    · simp [Y,h]
  have hc : P.card + N.card = Y.card := card_filter_add_card_filter_not _
  by_cases he : N.card ≤ P.card
  · refine ⟨f,P,by omega, fun _ h => (mem_filter.mp h).2, ?_⟩
    exact fun _ h => hf _ (mem_erase.mp (mem_filter.mp h).1).2
  · refine ⟨-f,N.image Neg.neg, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ neg_injective]
      omega
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have hx0 := (mem_erase.mp hx).1
      omega
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,hy'⟩ := hf _ (mem_erase.mp (mem_filter.mp hx).1).2
      exact ⟨y,hy,by simp [hy']⟩

theorem nat_model (S : Finset V) :
    ∃ (f : V →ₗ[ℚ] ℚ) (A : Finset ℕ), S.card ≤ 2*A.card + 1 ∧
      (∀ z ∈ A, 0 < z) ∧ ∀ z ∈ A, ∃ x ∈ S, f x = (z : ℚ) := by
  obtain ⟨f,X,hX,hp,hf⟩ := one_sign S
  have hi : Set.InjOn Int.toNat ↑X := by
    intro x hx y hy h
    have := hp _ hx
    have := hp _ hy
    omega
  refine ⟨f, X.image Int.toNat, by rwa [card_image_of_injOn hi], ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have := hp _ hx
    omega
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,hy'⟩ := hf _ hx
    refine ⟨y,hy,hy'.trans ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg (hp _ hx).le).symm


theorem pull_back {S : Finset V} {A : Finset ℕ} {h : ℕ}
    (f : V →ₗ[ℚ] ℚ) (hf : ∀ z ∈ A, ∃ x ∈ S, f x = (z : ℚ))
    (hs : Strong A h) :
    ∃ T ⊆ S, T.card = h ∧ AddDissociated (T : Set V) := by
  classical
  obtain ⟨a,ha,hd⟩ := hs
  choose x hx hx' using fun i => hf _ (ha i)
  have hi : Function.Injective x := by
    intro i j h
    have hq : (a i : ℚ) = a j := by rw [← hx' i,h,hx' j]
    exact hd.injective (by exact_mod_cast hq)
  refine ⟨univ.image x, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hx i
  · simp [card_image_of_injective _ hi]
  · intro s hs t ht hst
    obtain ⟨U,rfl⟩ := subset_univ_image_iff.mp (show s ⊆ univ.image x from hs)
    obtain ⟨W,rfl⟩ := subset_univ_image_iff.mp (show t ⊆ univ.image x from ht)
    have he : (∑ v ∈ U.image x, v) = ∑ v ∈ W.image x, v := hst
    rw [sum_image hi.injOn, sum_image hi.injOn] at he
    have he' := congrArg f he
    simp only [map_sum, hx'] at he'
    have hh : U.sum a = W.sum a := by exact_mod_cast he'
    exact congrArg (Finset.image x) (hd.sum_injective hh)

/-- Explicit finite version, valid for all rational vector spaces. -/
theorem large (m : ℕ) (S : Finset V)
    (hh : level (m+1) ≤ Nat.log 2 S.card + m) :
    ∃ T ⊆ S, T.card = Nat.log 2 S.card + m ∧ AddDissociated (T : Set V) := by
  obtain ⟨f,A,hA,hp,hf⟩ := nat_model S
  apply pull_back f hf
  apply strong_positive _ _ (m+1) hh hp
  have hl : 0 < Nat.log 2 S.card := by unfold level at hh; omega
  have hn : S.card ≠ 0 := by intro he; simp [he] at hl
  have he : 2^(Nat.log 2 S.card) ≤ 2*A.card := by
    have hs := Nat.pow_log_le_self 2 hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [hk,pow_succ] at hs ⊢
    omega
  rw [pow_add, pow_succ 2 m]
  exact (Nat.mul_le_mul_right _ he).trans (by ring_nf; exact le_rfl)

/-- Integer version of (log log n)/3 - 4 log log log n - O(1). -/
def gain (n : ℕ) : ℕ :=
  let j := Nat.log 2 (Nat.log 2 n)
  j/3 - (56 + 4*Nat.log 2 j)

theorem rate_condition {n : ℕ} (h : 2^164 ≤ Nat.log 2 n) :
    level (gain n+1) ≤ Nat.log 2 n + gain n := by
  let j := Nat.log 2 (Nat.log 2 n)
  let m := gain n
  have hm : m = j/3 - (56 + 4*Nat.log 2 j) := rfl
  change level (m+1) ≤ _ + m
  by_cases hz : m = 0
  · rw [hz]
    exact (show level (0+1) ≤ 2^164 by decide).trans (by omega)
  have hj := Nat.log_mono_right (b := 2) (show m+1 ≤ j by omega)
  have ha : 3*(lower (m+1)+1)+2 ≤ j := by unfold lower; omega
  have hb : cut (m+1) * 4 ≤ Nat.log 2 n := by
    change 2^(3*(lower (m+1)+1)) * 2^2 ≤ _
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) ha).trans (Nat.pow_log_le_self _ (by omega))
  have hc : 2 ≤ cut (m+1) := by
    simpa [cut] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 3*(lower (m+1)+1) by omega)
  unfold level
  omega

/-- Uniform quantitative improvement, with an explicit error term in the third logarithm. -/
theorem erdos963_rate (S : Finset ℝ) (h : 2^164 ≤ Nat.log 2 S.card) :
    ∃ T ⊆ S, T.card = Nat.log 2 S.card + gain S.card ∧ AddDissociated (T : Set ℝ) :=
  large (gain S.card) S (rate_condition h)

/-- Uniform asymptotic improvement for Erdős 963 over the reals. -/
theorem erdos963_plus (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ, S.card = n →
      ∃ T ⊆ S, T.card = Nat.log 2 n + m ∧ AddDissociated (T : Set ℝ) := by
  filter_upwards [eventually_ge_atTop (2^level (m+1) : ℕ)] with n hn
  intro S hS
  subst n
  have hp : 0 < S.card := lt_of_lt_of_le (by positivity) hn
  exact large m S (le_add_right ((Nat.le_log_iff_pow_le (by decide) hp.ne').mpr hn))

/-- The original lower bound for all sufficiently large sizes. -/
theorem erdos963_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ, S.card = n →
      ∃ T ⊆ S, T.card = Nat.log 2 n ∧ AddDissociated (T : Set ℝ) := by
  simpa using erdos963_plus 0

end Astra963

#print axioms Astra963.erdos963_rate
#print axioms Astra963.erdos963_plus
#print axioms Astra963.erdos963_eventually

