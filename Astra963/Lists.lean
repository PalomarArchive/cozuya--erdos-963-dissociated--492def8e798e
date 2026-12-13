module

public import Astra963.ListVariance

/-! Prescribe a finite list of labels and residues while preserving every
signed relation. The input lists need not be disjoint. -/

@[expose] public section

namespace Astra963
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def Preserves (x b : I → ℕ) : Prop :=
  ∀ e : I → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i * (x i:ℤ)) = 0 →
    (∑ i, e i * (b i:ℤ)) = 0

namespace Grid
private theorem no_wrap {M : ℕ} (hM : 0 < M) (s : I → ℕ) (hs : ∀ i, 0 < s i)
    (hsum : (∑ i, 1/(s i:ℝ)) < 1) (y : I → ℕ) (hy : ∀ i, s i * y i < M)
    (e : I → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : ((∑ i, e i * (y i:ℤ) : ℤ) : ZMod M) = 0) :
    ∑ i, e i * (y i:ℤ) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hz
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [← Int.ofNat_lt,Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos (show (0:ℤ) < M by exact_mod_cast hM)]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  have h : (∑ i, (|e i * (y i:ℤ)|:ℝ)) < M := by
    apply lt_of_le_of_lt _ (show (∑ i, 1/(s i:ℝ)) * (M:ℝ) < M by
      simpa using (mul_lt_mul_of_pos_right hsum hM'))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have h₀ : |e i * (y i:ℤ)| ≤ (y i:ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      simpa using (mul_le_mul_of_nonneg_right (he i) (Int.natCast_nonneg (y i)))
    apply le_trans (show (|e i * (y i:ℤ)|:ℝ) ≤ (y i:ℝ) by exact_mod_cast h₀)
    rw [one_div, le_inv_mul_iff₀ (by exact_mod_cast hs i)]
    exact_mod_cast (hy i).le
  exact_mod_cast h

private theorem linear_row {P p : ℕ} [NeZero P] [Fact p.Prime]
    (u : Three P) (v : Coeff p) (e : I → ℤ) (x : I → ℕ) :
    ((∑ i, e i * ((measureRow u v (x i)).val:ℤ) : ℤ) : ZMod p) =
    v.1 * ((∑ i, e i * (x i:ℤ) : ℤ) : ZMod p) +
    ∑ j : Fin 3, v.2 j * ((∑ i, e i * (res (slot u j) (x i):ℤ) : ℤ) : ZMod p) := by
  push_cast
  simp only [ZMod.natCast_zmod_val, measureRow, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

private theorem linear_grid {P : ℕ} [NeZero P] (u : ZMod P) (e : I → ℤ) (x : I → ℕ) :
    ((∑ i, e i * (res u (x i):ℤ) : ℤ) : ZMod P) =
      u * ((∑ i, e i * (x i:ℤ) : ℤ) : ZMod P) := by
  push_cast
  simp only [res,ZMod.natCast_zmod_val, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem pres {P p : ℕ} [NeZero P] [Fact p.Prime]
    (s : I → ℕ) (hs : ∀ i, 0 < s i) (hsum : (∑ i, 1/(s i:ℝ)) < 1)
    (x : I → ℕ) (u : Three P) (v : Coeff p)
    (hu : ∀ j : Fin 3, ∀ i, s i * res (slot u j) (x i) < P)
    (hv : ∀ i, s i * (measureRow u v (x i)).val < p) :
    Preserves x (fun i => (measureRow u v (x i)).val) := by
  intro e he hrel
  have h : ∀ j : Fin 3, ∑ i, e i * (res (slot u j) (x i):ℤ) = 0 := by
    intro j
    apply no_wrap (NeZero.pos P) s hs hsum _ (hu j) e he
    rw [linear_grid,hrel]
    simp
  apply no_wrap (Fact.out : p.Prime).pos s hs hsum _ hv e he
  rw [linear_row,hrel]
  simp only [h,Int.cast_zero, mul_zero, sum_const_zero, add_zero]

omit [Fintype I] in
private theorem seen_ok {P p s L c x : ℕ} [NeZero P] [Fact p.Prime]
    (u : Three P) (v : Coeff p) (hc : c < L) (hs : 0 < s)
    (h : seen s (target p L c s) (u,v) x ≠ 0) :
    (∀ j : Fin 3, s * res (slot u j) x < P) ∧
    s * (measureRow u v x).val < p ∧ ∃ a : ℕ, (measureRow u v x).val = L*a+c := by
  simp only [seen, cube, ne_eq, mul_eq_zero, not_or] at h
  have H : ∀ z : ZMod P, hit s z x ≠ 0 → s * res z x < P := by
    intro z hh
    by_contra hn
    simp [hit,hn] at hh
  refine ⟨?_, target_mem hc hs ?_⟩
  · intro j
    fin_cases j
    · exact H _ h.1.1.1
    · exact H _ h.1.1.2
    · exact H _ h.1.2
  · by_contra hn
    exact h.2 (ite_eq_right hn)

end Grid

/-- A quantitative simultaneous selection result for arbitrary finite lists. -/
theorem sample_lists (S : I → Finset ℕ) (s L c : I → ℕ)
    (hS : ∀ i, ∀ x ∈ S i, 0 < x) (hs : ∀ i, 0 < s i)
    (hc : ∀ i, c i < L i) (hm : ∀ i, 65536*L i*(s i)^12 ≤ (S i).card)
    (hsum : (∑ i, 1/(s i:ℝ)) < 1) :
    ∃ x b : I → ℕ, (∀ i, x i ∈ S i) ∧ (∀ i, ∃ a : ℕ, b i = L i*a+c i) ∧ Preserves x b := by
  classical
  let P := ∏ i, ∏ x ∈ S i, s i * x
  have hP₀ : 0 < P := prod_pos (fun i _ => prod_pos (fun x hx => mul_pos (hs i) (hS i x hx)))
  have : NeZero P := ⟨hP₀.ne'⟩
  have hP : ∀ i, ∀ x ∈ S i, s i*x ∣ P := by
    intro i x hx
    exact (dvd_prod_of_mem (fun y => s i*y) hx).trans
      (dvd_prod_of_mem (fun j => ∏ y ∈ S j, s j*y) (mem_univ i))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (P*P + (∑ i, s i*L i) + 1)
  have : Fact p.Prime := ⟨hprime⟩
  have hp' : ∀ i, s i*L i ≤ p := by
    intro i
    apply le_trans (single_le_sum (f:=fun j => s j*L j) (fun _ _ => Nat.zero_le _) (mem_univ i))
    omega
  obtain ⟨⟨u,v⟩,hz⟩ := Grid.simultaneous S s L c hS hs hc hm hsum hP (by omega : P*P < p) hp'
  choose x hx hx' using hz
  have hh := fun i => Grid.seen_ok u v (hc i) (hs i) (hx' i)
  exact ⟨x,_,hx,fun i => (hh i).2.2, Grid.pres s hs hsum x u v
    (fun j i => (hh i).1 j) (fun i => (hh i).2.1)⟩

end
end Astra963
