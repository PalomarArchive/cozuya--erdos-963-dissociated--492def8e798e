module

public import Astra963.Pools
public import Astra963.Lists

/-!
A deterministic certificate consists of pools of labels and one congruence
for each pool. It forbids simultaneous relations in the labels and the
chosen representatives of the congruences.
-/

@[expose] public section

namespace Astra963
open Finset
variable {I : Type} [Fintype I]

def Admissible (T : I → Finset ℕ) (L c : I → ℕ) : Prop :=
  ∀ x : I → ℕ, (∀ i, x i ∈ T i) → ∀ (a : I → ℕ) (e : I → ℤ),
    (∀ i, |e i| ≤ 1) → (∑ i, e i * (x i:ℤ)) = 0 →
    (∑ i, e i * ((L i*a i+c i:ℕ):ℤ)) = 0 → e = 0

/-- Capacity C suffices to pay for a certificate of size h, even if all
sample-size requirements are scaled up by any positive factor A. -/
def Capacity (h C : ℕ) : Prop :=
  ∀ (A : ℕ), 0 < A → ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → A*C ≤ S.card →
    ∃ (J : Type) (_ : Fintype J), Fintype.card J = h ∧
    ∃ (T : J → Finset ℕ) (s L c : J → ℕ), (∀ i, T i ⊆ S) ∧
      (∀ i, 0 < s i) ∧ (∀ i, c i < L i) ∧
      (∀ i, A * (65536 * L i * (s i)^12) ≤ (T i).card) ∧
      (∑ i, 1/(s i:ℝ)) < 1 ∧ Admissible T L c

theorem Capacity.strong {h C : ℕ} (hu : Capacity h C) (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hS : C ≤ S.card) : Strong S h := by
  obtain ⟨J,inst,hJ,T,s,L,c,hT,hs,hc,hm,hz,ha⟩ := hu 1 (by decide) S hpos (by simpa)
  obtain ⟨x,b,hx,hb,h⟩ := sample_lists T s L c (fun i x hx => hpos x (hT i hx))
    hs hc (fun i => by simpa using hm i) hz
  choose a hba using hb
  refine strong_of_family hJ x (fun i => hT i (hx i)) ?_
  intro e he hx'
  apply ha x hx a e he hx'
  simpa only [hba] using h e he hx'

private theorem imbalance {t r z : ℕ} (hI : Fintype.card I = t)
    (hz : 0 < z) (hr : 0 < r)
    (x : I → ℕ) (y : Fin r → ℕ) (hx : ∀ i, x i ≤ z)
    (hy : ∀ j, 4*(r:ℤ)*|(y j:ℤ)-z| ≤ z) (e : I → ℤ) (d : Fin r → ℤ)
    (he : ∀ i, |e i| ≤ 1) (hd : ∀ j, |d j| ≤ 1)
    (hrel : (∑ i, e i * (x i:ℤ)) + ∑ j, d j * (y j:ℤ) = 0) :
    |∑ j, d j| ≤ (t:ℤ) := by
  have hz' : 0 < (z:ℤ) := by exact_mod_cast hz
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr
  have h₀ : |∑ i, e i * (x i:ℤ)| ≤ (t:ℤ)*z := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b:=∑ _i : I, (z:ℤ))
    · apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      exact le_trans (mul_le_mul_of_nonneg_right (he i) (Int.natCast_nonneg _))
        (by simpa using hx i)
    · simp [hI]
  have h₁ : |∑ j, d j * ((y j:ℤ)-z)| < (z:ℤ) := by
    have hh := scaled_bound d (fun j => (y j:ℤ)-z) hd _ _ (by positivity) hy
    have hz₀ : 0 < (r:ℤ)*z := by positivity
    apply lt_of_mul_lt_mul_left _ hr'.le
    rw [mul_assoc] at hh
    linarith only [hh,hz₀]
  have h₂ : |∑ j, d j| * (z:ℤ) =
      |(∑ i, e i * (x i:ℤ)) + ∑ j, d j * ((y j:ℤ)-z)| := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul,← add_sub_assoc,hrel,zero_sub,abs_neg]
    rw [abs_mul,abs_of_pos hz']
  by_contra! h
  have h₃ := mul_le_mul_of_nonneg_right (show (t:ℤ)+1 ≤ |∑ j, d j| by omega) hz'.le
  rw [h₂,add_mul,one_mul] at h₃
  exact (not_lt.mpr h₃) ((abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h₀ h₁))


private theorem peel {t r q : ℕ} (hq : 0 < q) (b : Fin r → ℕ)
    (hb : BalancedModular q b) (u : I → ℕ) (v : Fin r → ℕ)
    (e : I → ℤ) (d : Fin r → ℤ) (hd : ∀ j, |d j| ≤ 1)
    (ht : |∑ j, d j| ≤ (t:ℤ))
    (hrel : (∑ i, e i * (((t+1)*q*u i:ℕ):ℤ)) +
      ∑ j, d j * (((t+1)*q*v j+((t+1)*b j+1):ℕ):ℤ) = 0) :
    d = 0 ∧ (∑ i, e i * (u i:ℤ)) = 0 := by
  let Q := ((t:ℤ)+1)*q
  have hQ : 0 < Q := by unfold Q; positivity
  have hx : Q * (∑ i, e i * (u i:ℤ)) + Q * (∑ j, d j * (v j:ℤ)) +
      (((t:ℤ)+1) * (∑ j, d j * (b j:ℤ)) + ∑ j, d j) = 0 := by
    push_cast at hrel
    simp only [Q,mul_sum, mul_add, mul_one,sum_add_distrib,mul_left_comm,mul_comm] at hrel ⊢
    linarith only [hrel]
  have hd₀ : d = 0 := by
    apply split_balance b hb d hd ht
    refine ⟨-((∑ i, e i * (u i:ℤ)) + ∑ j, d j * (v j:ℤ)),?_⟩
    change _ = Q * _
    rw [mul_neg,mul_add]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hx)
  simp only [hd₀,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,add_zero] at hx
  exact ⟨hd₀,(mul_eq_zero.mp hx).resolve_left hQ.ne'⟩

theorem Admissible.combine {t r q : ℕ} (hI : Fintype.card I = t)
    (hr : 0 < r) (hq : 0 < q) (b : Fin r → ℕ) (hb : BalancedModular q b)
    (T : I → Finset ℕ) (L c : I → ℕ) (ha : Admissible T L c)
    (V : Finset ℕ) (hv : ∀ z ∈ V, 0 < z)
    (hle : ∀ i, ∀ x ∈ T i, ∀ y ∈ V, x ≤ y) (hn : Narrow (4*r) V) :
    Admissible (Sum.elim T (fun _ : Fin r => V))
      (Sum.elim (fun i => (t+1)*q*L i) (fun _ => (t+1)*q))
      (Sum.elim (fun i => (t+1)*q*c i) (fun j => (t+1)*b j+1)) := by
  intro x hx a f hf hrel hrel'
  let u := fun i => x (Sum.inl i)
  let v := fun j => x (Sum.inr j)
  let e := fun i => f (Sum.inl i)
  let d := fun j => f (Sum.inr j)
  have hu : ∀ i, u i ∈ T i := fun i => hx _
  have hv' : ∀ j, v j ∈ V := fun j => hx _
  have he : ∀ i, |e i| ≤ 1 := fun i => hf _
  have hd : ∀ j, |d j| ≤ 1 := fun j => hf _
  rw [Fintype.sum_sum_type] at hrel hrel'
  change (∑ i, e i * (u i:ℤ)) + (∑ j, d j * (v j:ℤ)) = 0 at hrel
  let j₀ : Fin r := ⟨0,hr⟩
  have ht := imbalance hI (hv _ (hv' j₀)) hr u v
    (fun i => hle i _ (hu i) _ (hv' j₀))
    (fun j => by simpa using hn _ (hv' j) _ (hv' j₀)) e d he hd hrel
  have hpeel := peel hq b hb (fun i => L i * a (Sum.inl i) + c i)
    (fun j => a (Sum.inr j)) e d hd ht
  have hl : d = 0 ∧ (∑ i, e i * ((L i * a (Sum.inl i) + c i:ℕ):ℤ)) = 0 := by
    apply hpeel
    simp only [mul_add ((t+1)*q), ← mul_assoc ((t+1)*q),Sum.elim_inl,Sum.elim_inr] at hrel' ⊢
    exact hrel'
  simp only [hl.1,Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at hrel
  have he₀ := ha u hu (fun i => a (Sum.inl i)) e he hrel hl.2
  ext i
  cases i with
  | inl i => exact congrFun he₀ i
  | inr i => exact congrFun hl.1 i


omit [Fintype I] in
private theorem reciprocal_bound (h r : ℕ) (hh : 0 < h) (hr : r ≤ h) :
    (∑ _j : Fin r, 1/((2*h:ℕ):ℝ)) ≤ 1/2 := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (r:ℝ)]
  gcongr

def stepCost (h r Q C : ℕ) := 4096*Q*C + 2*h*((4*r+1)*(65536*Q*(2*h)^12))

/-- Applying the balanced modular certificate once. -/
theorem Capacity.step {t r C q : ℕ} (hu : Capacity t C)
    (ht : 0 < t) (hr : 0 < r) (hq : 0 < q)
    (b : Fin r → ℕ) (hb : BalancedModular q b) (hb' : ∀ j, b j < q) :
    Capacity (t+r) (stepCost (t+r) r ((t+1)*q) C) := by
  classical
  intro A hA S hpos hS
  let h := t+r
  let Q := (t+1)*q
  let M := (A*4096*Q)*C
  let N := A*(65536*Q*(2*h)^12)
  have hh : 0 < h := by unfold h; omega
  have hQ : 0 < Q := by unfold Q; positivity
  have hn : 0 < N := by unfold N; positivity
  have hc : M + 2*h*((4*r+1)*N) ≤ S.card := by
    apply le_trans _ hS
    apply le_of_eq
    unfold M N h Q stepCost
    ring
  rcases pool_choice S hpos hn hc with ⟨U,hU,V,hV,hU',hV',hle,hnr⟩ | ⟨T,hT,hT',ha⟩
  · obtain ⟨J,inst,hJ,T,s,L,c,hT,hs,hl,hm,hz,ha⟩ := hu (A*4096*Q) (by positivity)
      U (fun x hx => hpos x (hU hx)) hU'
    refine ⟨J ⊕ Fin r,inferInstance,by simp [hJ],
      Sum.elim T (fun _ => V),Sum.elim (fun i => 2*s i) (fun _ => 2*h),
      Sum.elim (fun i => Q*L i) (fun _ => Q),
      Sum.elim (fun i => Q*c i) (fun j => (t+1)*b j+1),
      ?_,?_,?_,?_,?_,Admissible.combine hJ hr hq b hb T L c ha V
        (fun _ hy => hpos _ (hV hy)) (fun i x hx => hle x (hT i hx)) hnr⟩
    · intro i
      cases i with
      | inl i => exact (hT i).trans hU
      | inr j => exact hV
    · intro i
      cases i with
      | inl i => exact Nat.mul_pos (by decide) (hs i)
      | inr j => exact Nat.mul_pos (by decide) hh
    · intro i
      cases i with
      | inl i => exact (Nat.mul_lt_mul_of_pos_left (hl i) hQ)
      | inr j =>
        have he := Nat.mul_le_mul_left (t+1) (show b j+1 ≤ q from hb' j)
        rw [mul_add,mul_one] at he
        change (t+1)*b j+1 < (t+1)*q
        omega
    · intro i
      cases i with
      | inl i =>
        apply le_trans _ (hm i)
        simp only [Sum.elim_inl]
        exact le_of_eq (by ring)
      | inr j => exact hV'
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr]
      have hl₀ : (∑ i : J, 1/((2*s i:ℕ):ℝ)) < 1/2 := by
        rw [show (∑ i : J, 1/((2*s i:ℕ):ℝ)) = (∑ i, 1/(s i:ℝ))/2 by
          rw [sum_div]
          apply sum_congr rfl
          intro i _
          push_cast
          ring]
        exact div_lt_div_of_pos_right hz (by norm_num)
      exact (add_lt_add_of_lt_of_le hl₀ (reciprocal_bound h r hh (by unfold h; omega))).trans_eq
        (by norm_num)
  · refine ⟨Fin h,inferInstance,Fintype.card_fin _,T,fun _ => 2*h, fun _ => 1,fun _ => 0,
      hT,fun i => by positivity,fun i => Nat.zero_lt_one,?_,?_,?_⟩
    · intro i
      apply le_trans _ (hT' i)
      unfold N
      gcongr
      exact hQ
    · exact (reciprocal_bound h h hh le_rfl).trans_lt (by norm_num)
    · intro x hx a e he hrel _
      exact ha x hx e he hrel

end Astra963
