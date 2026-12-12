module

public import Astra963.NearRounding

/-! Assembling the d+1 different labels. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {S : Finset ℕ} {j d : ℕ}

private def kindOf : Fin d ⊕ Fin 3 → Kind := Sum.elim (fun _ => .early) (fun _ => .last)

private def mult : Fin d ⊕ Fin 3 → ℕ := Sum.elim (fun i => 2^i.val) (fun _ => 2^d)

private lemma mult_pos (i : Fin d ⊕ Fin 3) : 0 < mult i := by
  cases i <;> simp [mult]

private lemma combine (hs : Setup j S) (a : State) (p : Fin d ⊕ Fin 3 → Point)
    (h : Fin d ⊕ Fin 3 → ℝ) (N : ℤ)
    (hp : ∀ i, 0 ≤ h i ∧ p i ∈ pool (kindOf i) S (mult i) a (h i))
    (hf : Free (fun i => encode N (p (.inr i)))) (hc : ∑ i, h i < 1) :
    Select S (d+3) := by
  have hm (i) := mem_pool (hp i).2 hs (mult_pos i) (hp i).1
  apply reindex finSumFinEquiv p (fun i => (hm i).1)
  intro e he hx
  obtain ⟨hq,hk⟩ := round_twice (p:=p) (H:=mult) (a:=a) he hx
    (fun i => (hm i).2.2.1) (fun i => (hm i).2.2.2) hc
  have hodd (i : Fin d) : (p (.inl i)).2.2 % 2 = 1 := by
    exact (hm (.inl i)).2.1.resolve_left (by simp [kindOf])
  rw [Fintype.sum_sum_type] at hk
  have hk' : (∑ i : Fin d, e (.inl i) * ((2:ℤ)^i.val * (p (.inl i)).2.2)) +
      (2:ℤ)^d * (∑ i : Fin 3, e (.inr i)*(p (.inr i)).2.2) = 0 := by
    simp only [mult,Sum.elim_inl,Sum.elim_inr,Nat.cast_pow,Nat.cast_ofNat] at hk
    rw [mul_sum]
    simp_rw [mul_left_comm ((2:ℤ)^d) (e (.inr _))]
    exact hk
  obtain ⟨hl,hr⟩ := remove_early _ _ _ hodd (fun i => he (.inl i)) hk'
  have hl' (i : Fin d) : e (.inl i) = 0 := congrFun hl i
  rw [Fintype.sum_sum_type] at hx hq
  simp only [hl',zero_mul,sum_const_zero,zero_add] at hx hq
  have ht := encode_zero (p:=fun i => p (.inr i)) (e:=fun i => e (.inr i)) hf
    (fun i => he (.inr i)) hx hq hr
  funext i
  cases i with
  | inl i => exact hl' i
  | inr i => exact congrFun ht i

theorem setup_select (hs : Setup j S) : Select S (40+j+3) := by
  obtain ⟨J,hJ,a,hc⟩ := budget hs
  let d := 40+j
  let C (i : ℕ) := fee .early S (2^i) J a
  have he (i) : 0 ≤ C i := fee_nn ..
  have hn : 0 ≤ ∑ i ∈ range d, C i := sum_nonneg fun i _ => he i
  have hc' : (∑ i ∈ range d, C i) + fee .last S (2^d) J a < 1 := hc
  have h₁ : fee .last S (2^d) J a < 1 := by linarith only [hn,hc']
  have h₂ : (∑ i ∈ range d, C i) < 1 := by
    linarith only [fee_nn Kind.last S (2^d) J a,hc']
  have ha (i : Fin d) : C i.val < 1 :=
    (single_le_sum (f:=C) (s:=range d) (fun i _ => he i) (mem_range.mpr i.isLt)).trans_lt h₂
  choose q hq using fun i : Fin d => pick_early hs (by positivity : 0 < 2^i.val) hJ (ha i)
  obtain ⟨N,t,u,ht,hf,hu⟩ := pick_terminal hs (by positivity : 0 < 2^d) hJ h₁
  refine combine (d:=d) hs a (Sum.elim q t) (Sum.elim (fun i => C i.val) u) N ?_ hf ?_
  · intro i
    cases i with
    | inl i => exact ⟨he _,hq i⟩
    | inr i => exact ht i
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_eq_sum_range C d]
  exact lt_of_le_of_lt (add_le_add le_rfl hu) hc'

theorem large_case : LargeCase := by
  intro d hd S hs hn hr
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 42+j+1=40+j+3 by omega]
  exact setup_select ⟨hs,hn,hr⟩

/-- The strict positive-input bound, including the small-rank descent. -/
theorem positive (d : ℕ) (S : Finset ℕ) (hp : ∀ x ∈ S, 0 < x)
    (hs : 8*2^d ≤ S.card) : Select S (d+1) :=
  select_all large_case d S hp hs

end Astra963.Near
