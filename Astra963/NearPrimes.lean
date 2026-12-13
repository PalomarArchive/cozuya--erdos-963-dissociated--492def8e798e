module

public import Astra963.NearSieve

/-! A kernel-checked rational upper bound for the prime reciprocal square sum.
Through 500 we may overcount using a short sieve. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

private def keep (p : ℕ) : Prop :=
  p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
    (2 ≤ p ∧ Nat.gcd p 9699690 = 1)
private instance (p : ℕ) : Decidable (keep p) := by unfold keep; infer_instance

private def price (p : ℕ) := if keep p then 100000000/(p*p)+1 else 0

private def total : ℕ → ℕ
  | 0 => 0
  | n+1 => total n + price (n+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem small_prices : total 500 ≤ 20200000 := by decide +kernel

private lemma keep_prime {p : ℕ} (hp : Nat.Prime p) (hne : p ≠ 2) : keep p := by
  by_cases h : p ∣ 9699690
  · rw [show 9699690=2*3*5*7*11*13*17*19 by decide] at h
    simp only [hp.dvd_mul, (Nat.prime_two.dvd_iff_eq hp.ne_one),
      (by decide : Nat.Prime 3).dvd_iff_eq hp.ne_one, (by decide : Nat.Prime 5).dvd_iff_eq hp.ne_one,
      (by decide : Nat.Prime 7).dvd_iff_eq hp.ne_one, (by decide : Nat.Prime 11).dvd_iff_eq hp.ne_one,
      (by decide : Nat.Prime 13).dvd_iff_eq hp.ne_one, (by decide : Nat.Prime 17).dvd_iff_eq hp.ne_one,
      (by decide : Nat.Prime 19).dvd_iff_eq hp.ne_one] at h
    unfold keep
    omega
  unfold keep
  have hh := (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one
  have := hp.two_le
  omega

private lemma price_le {p : ℕ} (hp : Nat.Prime p) (hne : p ≠ 2) :
    1/(p:ℝ)^2 ≤ (price p:ℝ)/100000000 := by
  have h := Nat.div_add_mod 100000000 (p*p)
  have h₀ := hp.pos
  have h' := Nat.mod_lt 100000000 (show 0 < p*p by positivity)
  have hh : 100000000 ≤ price p * (p*p) := by
    rw [price,ite_eq_left (keep_prime hp hne),add_mul,one_mul,mul_comm (100000000 / (p*p))]
    omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, sq]
  exact_mod_cast hh

private theorem total_eq (n : ℕ) : total n = ∑ i ∈ range (n+1), price i := by
  induction n with
  | zero => rw [total,sum_range_one]; rfl
  | succ n ih => rw [total, ih,sum_range_succ _ (n+1)]


theorem odd_prime_sum (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hne : ∀ p ∈ P, p ≠ 2) :
    (∑ p ∈ P, 1/(p:ℝ)^2) ≤ 204/1000 := by
  have hsmall : (∑ p ∈ P with p ≤ 500, 1/(p:ℝ)^2) ≤ 202/1000 := by
    have hs : P.filter (· ≤ 500) ⊆ range (500+1) :=
      fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
    apply (sum_le_sum (s:=P.filter (· ≤ 500)) (fun p h =>
      price_le (hp p (mem_filter.mp h).1) (hne p (mem_filter.mp h).1))).trans
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← Nat.cast_sum,← total_eq]
    linarith only [show (total 500:ℝ) ≤ 20200000 by exact_mod_cast small_prices]
  have ht : (∑ p ∈ P with ¬p ≤ 500, 1/(p:ℝ)^2) ≤ 1/500 := by
    let M := 501+P.sup id
    have hM : 501 ≤ M := Nat.le_add_right _ _
    have hs : P.filter (fun p => ¬ p ≤ 500) ⊆ Ico 501 M := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      have hl : i ≤ P.sup id := le_sup (f:=id) hi
      exact mem_Ico.mpr (by unfold M; omega)
    let f := fun i : ℕ => -1 / ((i:ℝ)-1)
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    apply le_trans (b:=f M - f 501)
    · rw [← sum_Ico_sub f hM]
      apply sum_le_sum
      intro i hi
      have h : 501 ≤ (i:ℝ) := by exact_mod_cast (mem_Ico.mp hi).1
      have ha : 0 < (i:ℝ)-1 := by linarith
      have hb : 0 < (i:ℝ) := by linarith
      unfold f
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith
    have h : 501 ≤ (M:ℝ) := by exact_mod_cast hM
    have hf : f M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
    norm_num [show f 501 = -1/500 by norm_num [f]]
    linarith
  rw [← sum_filter_add_sum_filter_not P (· ≤ 500)]
  linarith

theorem prime_sum (o : Kind) (S : Finset ℕ) :
    (∑ p ∈ o.primes S, 1/(p:ℝ)^2) ≤ 2*(1-o.alpha) := by
  cases o with
  | early =>
    have h := odd_prime_sum (Kind.early.primes S) (fun _ h => Kind.prime h)
      (fun _ h => (mem_filter.mp h).2.resolve_left (by decide))
    norm_num [Kind.alpha] at *
    exact h
  | last =>
    let P := Kind.last.primes S
    have h := odd_prime_sum (P.erase 2) (fun _ h => Kind.prime (mem_erase.mp h).2)
      (fun _ h => (mem_erase.mp h).1)
    change (∑ p ∈ P, _ ) ≤ _
    by_cases he : 2 ∈ P
    · rw [← add_sum_erase P _ he]
      norm_num [Kind.alpha] at *
      linarith
    rw [erase_eq_of_notMem he] at h
    norm_num [Kind.alpha] at *
    linarith

private lemma prod_lower (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    1 - (∑ p ∈ P, 1/(p:ℝ)^2) ≤ ∏ p ∈ P, (1 - 1/(p:ℝ)^2) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (hp p (mem_insert_self _ _)).two_le
    have hn : 0 ≤ 1-1/(p:ℝ)^2 :=
      sub_nonneg.mpr (div_le_self (by norm_num) (by nlinarith))
    rw [prod_insert h,sum_insert h]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (fun _ h => hp _ (mem_insert_of_mem h))) hn)
    have hs : 0 ≤ ∑ p ∈ P, 1/(p:ℝ)^2 := sum_nonneg (fun _ _ => by positivity)
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1/(p:ℝ)^2) hs]

def mass (o : Kind) (S : Finset ℕ) := ∑ x ∈ S, rho (o.sieve S) x

theorem mass_lower {S : Finset ℕ} (hr : Rare S) (o : Kind) :
    o.alpha * S.card ≤ mass o S := by
  let P := o.primes S
  let c (x p : ℕ) := if p ∣ x then 1/(p:ℝ)^2 else 0
  have h₁ (x : ℕ) : 1 - (∑ p ∈ P, c x p) ≤ rho (o.sieve S) x := by
    rw [rho_prod (o.squarefree S)]
    have he : ((o.sieve S).gcd x).primeFactors = P.filter (· ∣ x) := by
      unfold P
      rw [← o.factors S]
      have hg := Nat.gcd_pos_of_pos_left x (Nat.pos_of_ne_zero (o.nz S))
      ext p
      simp [Nat.mem_primeFactors,Nat.dvd_gcd_iff, o.nz S,hg.ne',and_assoc]
    unfold c
    rw [he,← sum_filter]
    exact prod_lower _ (fun _ h => Kind.prime (mem_filter.mp h).1)
  have h₂ (p) (hp : p ∈ P) : (∑ x ∈ S, c x p) ≤ (S.card:ℝ)/2 * (1/(p:ℝ)^2) := by
    have hh : 2*((S.filter (p ∣ ·)).card:ℝ) < S.card := by
      exact_mod_cast hr p (Kind.prime hp).two_le
    unfold c
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply le_trans _ (sum_le_sum (s:=S) fun x _ => h₁ x)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm]
  have h := sum_le_sum h₂
  rw [← mul_sum] at h
  have hb := mul_le_mul_of_nonneg_left (prime_sum o S) (show 0 ≤ (S.card:ℝ)/2 by positivity)
  unfold P at *
  linarith
end Astra963.Near
