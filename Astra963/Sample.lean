module

public import Astra963.Imports

/-!
Finite sampling via an affine map over a prime field.
Everything below is an integer count, including the variance estimate.
-/

@[expose] public section

open Finset
namespace Astra963

abbrev Draw (p : ℕ) := ZMod p × ZMod p
variable {p : ℕ} [Fact p.Prime]

def put (d : Draw p) (x : ℕ) : ZMod p := d.1 * x + d.2

def hits (S : Finset ℕ) (U : Finset (ZMod p)) (d : Draw p) : Finset ℕ :=
  S.filter (fun x => put d x ∈ U)

private def score (U : Finset (ZMod p)) (z : ZMod p) : ℤ :=
  (p : ℤ) * (if z ∈ U then 1 else 0) - U.card

private theorem score_sum (U : Finset (ZMod p)) :
    ∑ z, score U z = 0 := by
  simp [score, Finset.sum_sub_distrib, ZMod.card, mul_comm]

private theorem score_square (U : Finset (ZMod p)) :
    (∑ z, score U z * score U z) ≤ (p : ℤ)^2 * U.card := by
  have h : ∀ z, score U z * score U z =
      ((p:ℤ)^2 - 2 * (p:ℤ) * U.card) * (if z ∈ U then 1 else 0) +
        (U.card : ℤ)^2 := by
    intro z
    unfold score
    split <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_boole, filter_mem_eq_inter,
    univ_inter, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  nlinarith [show 0 ≤ (p:ℤ) * (U.card : ℤ)^2 by positivity]

private theorem score_diag (U : Finset (ZMod p)) (x : ℕ) :
    (∑ d, score U (put d x) * score U (put d x)) ≤ (p : ℤ)^3 * U.card := by
  let f : Draw p → Draw p := fun d => (d.1, put d x)
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [f, put, Prod.mk.injEq] at h
    rcases h with ⟨rfl,h⟩
    simpa using h
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  rw [show (∑ d, score U (put d x) * score U (put d x)) =
      ∑ d : Draw p, score U d.2 * score U d.2 from
        e.sum_comp (fun d => score U d.2 * score U d.2)]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (score_square U) (Int.natCast_nonneg p)).trans (by
    ring_nf; exact le_rfl)

private theorem score_off (U : Finset (ZMod p)) {x y : ℕ} (hx : x < p)
    (hy : y < p) (hne : x ≠ y) :
    (∑ d, score U (put d x) * score U (put d y)) = 0 := by
  have hxy : (x : ZMod p) - y ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hne (by simpa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using congrArg ZMod.val h)
  let f : Draw p → Draw p := fun d => (put d x, put d y)
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [f, put, Prod.mk.injEq] at h
    have ha : a = c := by
      apply mul_right_cancel₀ hxy
      linear_combination h.1 - h.2
    subst c
    simpa using h.1
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  rw [show (∑ d, score U (put d x) * score U (put d y)) =
      ∑ d : Draw p, score U d.1 * score U d.2 from
        e.sum_comp (fun d => score U d.1 * score U d.2)]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, score_sum, mul_zero, sum_const_zero]

private theorem score_hits (S : Finset ℕ) (U : Finset (ZMod p)) (d : Draw p) :
    (∑ x ∈ S, score U (put d x)) =
      (p:ℤ) * (hits S U d).card - S.card * (U.card : ℤ) := by
  simp only [score, hits, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_boole, sum_const,
    nsmul_eq_mul]

theorem hits_variance (S : Finset ℕ) (U : Finset (ZMod p))
    (hS : ∀ x ∈ S, x < p) :
    (∑ d : Draw p, ((p:ℤ) * (hits S U d).card - S.card * (U.card : ℤ))^2)
      ≤ (p:ℤ)^3 * (S.card * (U.card : ℤ)) := by
  simp only [← score_hits, sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, if x = y then (p:ℤ)^3 * U.card else 0 := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      apply sum_le_sum
      intro y hy
      by_cases he : x = y
      · subst y
        rw [ite_eq_left rfl]
        exact score_diag U x
      · rw [ite_eq_right he, score_off U (hS _ hx) (hS _ hy) he]
    _ = _ := by
      simp only [sum_ite_eq]
      rw [← sum_filter]
      simp
      ring


private def bad (S : Finset ℕ) (U : Finset (ZMod p)) (n : ℕ) : Finset (Draw p) :=
  Finset.univ.filter (fun d => (hits S U d).card < n)

private theorem bad_ineq (S : Finset ℕ) (U : Finset (ZMod p)) (n : ℕ)
    (hS : ∀ x ∈ S, x < p) (hn : 2*p*n ≤ S.card * U.card) :
    (bad S U n).card * (S.card * U.card)^2 ≤ 4 * p^3 * (S.card * U.card) := by
  let v := fun d : Draw p =>
    ((p:ℤ) * (hits S U d).card - S.card * (U.card : ℤ))^2
  let L : ℤ := S.card * (U.card : ℤ)
  have h : ((bad S U n).card : ℤ) * L^2 ≤ 4 * (p:ℤ)^3 * L := by
    calc
      _ = ∑ _d ∈ bad S U n, L^2 := by simp
      _ ≤ ∑ d ∈ bad S U n, 4 * v d := by
        apply sum_le_sum
        intro d hd
        have hh : 2*(p:ℤ)*(hits S U d).card ≤ L := by
          have hd' := (mem_filter.mp hd).2
          unfold L
          exact_mod_cast (Nat.mul_le_mul_left (2*p) (le_of_lt hd')).trans hn
        change L^2 ≤ 4 * ((p:ℤ) * (hits S U d).card - L)^2
        nlinarith [mul_nonneg (sub_nonneg.mpr hh)
          (show 0 ≤ (p:ℤ)*(hits S U d).card by positivity), sq_nonneg (L-2*(p:ℤ)*(hits S U d).card)]
      _ ≤ ∑ d, 4 * v d := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => by dsimp [v]; positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hits_variance S U hS) (by decide)
  unfold L at h
  exact_mod_cast h

private theorem bad_bound (S : Finset ℕ) (U : Finset (ZMod p)) (n w : ℕ)
    (hw : 0 < w) (hS : ∀ x ∈ S, x < p) (hn : 2*p*n ≤ S.card * U.card)
    (hμ : 16*p*w ≤ S.card * U.card) :
    4*w*(bad S U n).card ≤ p*p := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hu : 0 < S.card * U.card := lt_of_lt_of_le (by positivity) hμ
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*p*(S.card*U.card) by positivity)
  calc
    _ = (bad S U n).card * (16*p*w) * (S.card*U.card) := by ring
    _ ≤ (bad S U n).card * (S.card*U.card)^2 := by
      rw [sq, ← mul_assoc (bad S U n).card (S.card*U.card)]
      gcongr
    _ ≤ 4 * p^3 * (S.card * U.card) := bad_ineq S U n hS hn
    _ = _ := by ring

/-- One large class and r single hits can be obtained simultaneously. -/
theorem sample {r n : ℕ} (S T : Finset ℕ) (U : Finset (ZMod p))
    (V : Fin r → Finset (ZMod p)) (hS : ∀ x ∈ S, x < p)
    (hT : ∀ x ∈ T, x < p) (hn : 0 < n)
    (hU : 16*p*n ≤ S.card * U.card)
    (hV : ∀ i, 16*p*(r+1) ≤ T.card * (V i).card) :
    ∃ d : Draw p, n ≤ (hits S U d).card ∧ ∀ i, (hits T (V i) d).Nonempty := by
  classical
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  let B := bad S U n
  let C := Finset.univ.biUnion (fun i => bad T (V i) 1)
  have hB : 4 * B.card ≤ p*p := by
    have hn' : 2*p*n ≤ S.card * U.card := (by gcongr; norm_num : 2*p*n ≤ 16*p*n).trans hU
    exact bad_bound S U n 1 (by decide) hS hn'
      (by simpa using (Nat.mul_le_mul_left (16*p) hn).trans hU)
  have hC : 4 * C.card ≤ p*p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
    calc
      _ = 4 * (r+1) * C.card := by ring
      _ ≤ 4 * (r+1) * ∑ i, (bad T (V i) 1).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i : Fin r, p*p := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro i _
        exact bad_bound T (V i) 1 (r+1) (by omega) hT
          ((by gcongr <;> omega : 2*p*1 ≤ 16*p*(r+1)).trans (hV i)) (hV i)
      _ = r * (p*p) := by simp
      _ ≤ _ := by nlinarith
  have hs : ¬(univ : Finset (Draw p)) ⊆ B ∪ C := by
    intro hh
    have h := (card_le_card hh).trans (card_union_le _ _)
    simp only [card_univ, Draw, Fintype.card_prod, ZMod.card] at h
    have : 0 < p*p := by positivity
    omega
  obtain ⟨d,_,hd⟩ := not_subset.mp hs
  obtain ⟨hb,hc⟩ := not_or.mp (mt mem_union.mpr hd)
  refine ⟨d, le_of_not_gt (fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)), fun i => ?_⟩
  rw [← card_pos]
  by_contra hn'
  exact hc (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)


/-- Numbers of a prescribed residue and with small field representative. -/
def target (p Q a w : ℕ) : Finset (ZMod p) :=
  (range (p/(w*Q))).image (fun j => ((Q*j+a : ℕ) : ZMod p))

omit [Fact p.Prime] in
private theorem target_lt {Q a w j : ℕ} (ha : a < Q) (hw : 0 < w)
    (hj : j ∈ range (p/(w*Q))) : w * (Q*j + a) < p := by
  have hj' : j + 1 ≤ p/(w*Q) := mem_range.mp hj
  calc
    _ < w * (Q * (j+1)) := by rw [mul_add Q j 1, mul_one]; gcongr
    _ = (w*Q) * (j+1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hj').trans (Nat.mul_div_le _ _)

private theorem target_val {Q a w j : ℕ} (ha : a < Q) (hw : 0 < w)
    (hj : j ∈ range (p/(w*Q))) : (((Q*j+a : ℕ) : ZMod p)).val = Q*j+a := by
  apply ZMod.val_natCast_of_lt
  exact (Nat.le_mul_of_pos_left _ hw).trans_lt (target_lt ha hw hj)

theorem target_mem {Q a w : ℕ} (ha : a < Q) (hw : 0 < w)
    {z : ZMod p} (hz : z ∈ target p Q a w) :
    w * z.val < p ∧ ∃ j : ℕ, z.val = Q*j+a := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  rw [target_val ha hw hj]
  exact ⟨target_lt ha hw hj, j, rfl⟩

theorem target_size {Q a w : ℕ} (ha : a < Q) (hw : 0 < w)
    (hp : w*Q ≤ p) : p ≤ 2*(w*Q)*(target p Q a w).card := by
  have hQ : 0 < Q := by omega
  have h : (target p Q a w).card = p/(w*Q) := by
    unfold target
    rw [card_image_of_injOn, card_range]
    intro i hi j hj he
    have hv := congrArg ZMod.val he
    rw [target_val ha hw hi, target_val ha hw hj] at hv
    exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel hv)
  rw [h, mul_assoc]
  have hd : w*Q ≤ w*Q*(p/(w*Q)) := Nat.le_mul_of_pos_right _ (Nat.div_pos hp (by positivity))
  have he := Nat.mod_add_div p (w*Q)
  have hm := Nat.mod_lt p (show 0 < w*Q by positivity)
  omega

theorem target_enough {Q a w n N : ℕ} (ha : a < Q) (hw : 0 < w)
    (hp : w*Q ≤ p) (hN : 32*w*Q*n ≤ N) :
    16*p*n ≤ N*(target p Q a w).card := by
  calc
    _ ≤ 16*(2*(w*Q)*(target p Q a w).card)*n := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (target_size ha hw hp))
    _ = 32*w*Q*n*(target p Q a w).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hN

end Astra963
