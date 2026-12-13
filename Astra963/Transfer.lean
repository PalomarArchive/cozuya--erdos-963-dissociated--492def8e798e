module

public import Astra963.Moduli
public import Astra963.Sample

/-! Transfer of a short modular certificate to selected input labels. -/

@[expose] public section

open Finset
namespace Astra963

private theorem small_sum {t : ℕ} {M : ℤ} (ht : 0 < t)
    (e f : Fin t → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hf : ∀ i, 4 * (t:ℤ) * |f i| ≤ M) :
    4 * |∑ i, e i * f i| ≤ M := by
  have ht' : (0:ℤ) < t := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ ht'
  rw [← mul_assoc, mul_comm (t:ℤ) 4]
  exact scaled_bound e f he _ _ (by positivity) hf

private theorem small_pair {t r : ℕ} {M : ℤ} (hM : 0 < M) (ht : 0 < t) (hr : 0 < r)
    (e f : Fin t → ℤ) (d g : Fin r → ℤ)
    (he : ∀ i, |e i| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (hf : ∀ i, 4 * (t:ℤ) * |f i| ≤ M) (hg : ∀ i, 4 * (r:ℤ) * |g i| ≤ M)
    (hdiv : M ∣ (∑ i, e i * f i) + ∑ i, d i * g i) :
    (∑ i, e i * f i) + ∑ i, d i * g i = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  have hf' := small_sum ht e f he hf
  have hg' := small_sum hr d g hd hg
  have h := abs_add_le (∑ i, e i * f i) (∑ i, d i * g i)
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hM]
  omega

/-- Concentration around a common positive center enforces balance. -/
private theorem enforce_balance {t r z : ℕ} (hz : 0 < z) (ht : 0 < t) (hr : 0 < r)
    (e : Fin t → ℤ) (d : Fin r → ℤ) (x : Fin t → ℕ) (y : Fin r → ℕ)
    (he : ∀ i, |e i| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (hx : ∀ i, 4*(t:ℤ) * |(x i:ℤ) - z| ≤ z)
    (hy : ∀ i, 4*(r:ℤ) * |(y i:ℤ) - z| ≤ z)
    (hrel : (∑ i, e i * (x i : ℤ)) + ∑ i, d i * (y i : ℤ) = 0) :
    (∑ i, e i) + ∑ i, d i = 0 := by
  have hz' : 0 < (z:ℤ) := by exact_mod_cast hz
  have h : (∑ i, e i * ((x i : ℤ) - z)) + (∑ i, d i * ((y i : ℤ) - z)) =
      (z:ℤ) * (-((∑ i, e i) + ∑ i, d i)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    linear_combination hrel
  have h0 := small_pair hz' ht hr e (fun i => (x i : ℤ) - z) d (fun i => (y i : ℤ) - z)
    he hd hx hy ⟨_,h⟩
  rw [h, mul_eq_zero, or_iff_right hz'.ne', neg_eq_zero] at h0
  exact h0

variable {p : ℕ} [Fact p.Prime]

private theorem image_sum {t : ℕ} (a : Draw p) (e : Fin t → ℤ) (x : Fin t → ℕ) :
    (((∑ i, e i * ((put a (x i)).val : ℤ)) : ℤ) : ZMod p) =
      a.1 * (((∑ i, e i * (x i : ℤ)) : ℤ) : ZMod p) +
      a.2 * (((∑ i, e i) : ℤ) : ZMod p) := by
  push_cast
  simp only [ZMod.natCast_zmod_val, put, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem image_zero {t r : ℕ} (a : Draw p) (ht : 0 < t) (hr : 0 < r)
    (e : Fin t → ℤ) (d : Fin r → ℤ) (x : Fin t → ℕ) (y : Fin r → ℕ)
    (he : ∀ i, |e i| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (hx : ∀ i, 4*t*(put a (x i)).val < p) (hy : ∀ i, 4*r*(put a (y i)).val < p)
    (hrel : (∑ i, e i * (x i : ℤ)) + ∑ i, d i * (y i : ℤ) = 0)
    (hbal : (∑ i, e i) + ∑ i, d i = 0) :
    (∑ i, e i * ((put a (x i)).val : ℤ)) + ∑ i, d i * ((put a (y i)).val : ℤ) = 0 := by
  have hp : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply small_pair hp ht hr e (fun i => (put a (x i)).val) d
    (fun i => (put a (y i)).val) he hd
  · intro i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (hx i).le
  · intro i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (hy i).le
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, image_sum, image_sum]
    rw [add_add_add_comm, ← mul_add, ← mul_add, ← Int.cast_add, ← Int.cast_add,
      hrel, hbal]
    simp

/-- Combine t affine labels with r labels selected from translated classes. -/
theorem combine {t r q z : ℕ} (a : Draw p) (hz : 0 < z) (ht : 0 < t) (hr : 0 < r)
    (x : Fin t → ℕ) (y : Fin r → ℕ) (c : Fin r → ℕ)
    (ha : Aff x) (hc : BalancedModular q c)
    (hx : ∀ i, 4*(t:ℤ) * |(x i:ℤ) - z| ≤ z)
    (hy : ∀ i, 4*(r:ℤ) * |(y i:ℤ) - z| ≤ z)
    (hu : ∀ i, 4*t*(put a (x i)).val < p ∧
      ∃ j : ℕ, (put a (x i)).val = (t+1)*q*j+0)
    (hv : ∀ i, 4*r*(put a (y i)).val < p ∧
      ∃ j : ℕ, (put a (y i)).val = (t+1)*q*j+((t+1)*c i+1)) :
    SignedDistinct (Sum.elim x y) := by
  intro f hf hrel
  let e := fun i => f (Sum.inl i)
  let d := fun i => f (Sum.inr i)
  have he : ∀ i, |e i| ≤ 1 := fun _ => hf _
  have hd : ∀ i, |d i| ≤ 1 := fun _ => hf _
  rw [Fintype.sum_sum_type] at hrel
  change (∑ i, e i * (x i : ℤ)) + ∑ i, d i * (y i : ℤ) = 0 at hrel
  have hbal := enforce_balance hz ht hr e d x y he hd hx hy hrel
  have him := image_zero a ht hr e d x y he hd (fun i => (hu i).1)
    (fun i => (hv i).1) hrel hbal
  have hd0 := separate c hc (fun i => (put a (x i)).val) (fun i => (put a (y i)).val)
    (fun i => (hu i).2) (fun i => (hv i).2) e d he hd hbal him
  simp only [hd0, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at hrel hbal
  have he0 := ha e he hbal hrel
  ext i
  cases i with
  | inl i => exact congrFun he0 i
  | inr i => exact congrFun hd0 i


/-- Each scale in the proof uses a set in a short interval. -/
def Narrow (w : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, (w : ℤ) * |(x : ℤ) - z| ≤ z

theorem transfer {t r q : ℕ} (ht : 0 < t) (hr : 0 < r) (hq : 0 < q)
    (c : Fin r → ℕ) (hl : ∀ i, c i < q) (hc : BalancedModular q c)
    (S T : Finset ℕ) (hTS : T ⊆ S) (hpos : ∀ x ∈ S, 0 < x)
    (hS : Narrow (4*t) S) (hT : Narrow (4*r) T)
    (hN : 32*(4*t)*((t+1)*q)*2^t ≤ S.card)
    (hL : 32*(4*r)*((t+1)*q)*(r+1) ≤ T.card) :
    Strong S (t+r) := by
  let Q := (t+1)*q
  have hQ : 0 < Q := by unfold Q; positivity
  have hnT : T.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hL)
  obtain ⟨z,hz⟩ := hnT
  have hnS : S.Nonempty := ⟨z,hTS hz⟩
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (S.max' hnS + (4*t)*Q + (4*r)*Q + 1)
  have : Fact p.Prime := ⟨hprime⟩
  have hpS : ∀ x ∈ S, x < p := fun x hx => by have := S.le_max' x hx; omega
  let V := fun i => target p Q ((t+1)*c i+1) (4*r)
  have hV : ∀ i, (t+1)*c i+1 < Q := by
    intro i
    have hh := Nat.mul_le_mul_left (t+1) (show c i+1 ≤ q from hl i)
    unfold Q
    rw [mul_add, mul_one] at hh
    omega
  obtain ⟨a,ha,hb⟩ := sample (n := 2^t) S T (target p Q 0 (4*t)) V hpS
    (fun x hx => hpS x (hTS hx)) (by positivity)
    (target_enough hQ (by positivity) (by omega) hN)
    (fun i => target_enough (hV i) (by positivity) (by omega) hL)
  obtain ⟨x,hx,hxa⟩ := aff_of_card _ _ ha
  choose y hy using hb
  have hxs := fun i => (mem_filter.mp (hx i)).1
  have hyt := fun i => (mem_filter.mp (hy i)).1
  have hd := combine a (hpos z (hTS hz)) ht hr x y c hxa hc
    (fun i => by simpa using hS _ (hxs i) z (hTS hz))
    (fun i => by simpa using hT _ (hyt i) z hz)
    (fun i => target_mem hQ (by positivity) (mem_filter.mp (hx i)).2)
    (fun i => target_mem (hV i) (by positivity) (mem_filter.mp (hy i)).2)
  refine strong_of_family (by simp) _ ?_ hd
  intro i
  cases i with
  | inl i => exact hxs i
  | inr i => exact hTS (hyt i)

end Astra963
