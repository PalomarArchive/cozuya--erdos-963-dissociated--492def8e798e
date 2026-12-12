module

public import Astra963.NearBinary
public import Astra963.NearCharge
public import Mathlib.Data.Int.ModEq
public import Mathlib.Combinatorics.Pigeonhole

/-! A class modulo 32 splits into two classes modulo 64.
The dominant class controls the smaller by ternary representations. -/

@[expose] public section

namespace Astra963.Near
open Finset

variable {d : ℕ} {S : Finset ℤ}

lemma cancel_pow_two {x z : ℤ} (hx : x % 2 = 1) (k : ℕ)
    (h : (2:ℤ)^k ∣ z*x) : (2:ℤ)^k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    have hd : 2 ∣ z*x := (dvd_mul_right _ _).trans h
    have he : z%2=0 := by
      rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod, hx] at hd
      simpa using hd
    obtain ⟨a,rfl⟩ := Int.dvd_iff_emod_eq_zero.mpr he
    rw [mul_assoc] at h
    exact mul_dvd_mul_left _ (ih (Int.dvd_of_mul_dvd_mul_left (by decide) h))

private lemma charge_mod {a : Fin d → ℤ} {x : ℤ} (hx : x % 2 = 1)
    {k : ℕ} (ha : ∀ i, a i % (2^k) = x % (2^k))
    (e : Fin d → ℤ) (w : ℤ)
    (hr : (∑ i, e i * a i) % 2^k = (w * x) % 2^k) :
    (∑ i, e i) % (2^k) = w % (2^k) := by
  change Int.ModEq (2^k) _ _
  have hh : (2:ℤ)^k ∣ ∑ i, (e i * x - e i * a i) := by
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    have hi : a i ≡ x [ZMOD (2:ℤ)^k] := ha i
    exact dvd_mul_of_dvd_right hi.dvd _
  rw [sum_sub_distrib, ← sum_mul] at hh
  have ht : (∑ i, e i * a i) ≡ w*x [ZMOD (2:ℤ)^k] := hr
  apply Int.modEq_of_dvd
  apply cancel_pow_two hx
  rw [sub_mul]
  exact ((Int.modEq_of_dvd hh).symm.trans ht).dvd

lemma bounded_sum {e : Fin d → ℤ} (he : ∀ i, |e i| ≤ 1) : |∑ i, e i| ≤ (d:ℤ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s:=univ) (fun i _ => he i))

theorem Free.of_balanced {a : Fin d → ℤ} {x : ℤ} {k : ℕ}
    (hx : x%2=1) (ha : ∀ i, a i % (2^k) = x % (2^k))
    (hd : d < 2^k) (hb : Balanced a) : Free a := by
  intro e he hr
  apply hb e he _ hr
  have h := charge_mod hx ha e 0 (by simp [hr])
  have ht : (2:ℤ)^k ∣ ∑ i, e i := Int.modEq_zero_iff_dvd.mp h
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht
  have hh := (bounded_sum he).trans_lt (show (d:ℤ) < 2^k by exact_mod_cast hd)
  exact_mod_cast (show ((∑ i, e i).natAbs : ℤ) < ((2^k:ℤ).natAbs : ℤ) by
    rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos (show (0:ℤ)<2^k by positivity)]
    exact hh)

theorem represent {a : Fin d → ℤ} (hs : ¬ Has S (d+1))
    (ha : ∀ i, a i ∈ S) (hf : Free a) (x : ℤ) (hx : x ∈ S) :
    ∃ e : Fin d → ℤ, (∀ i, |e i| ≤ 1) ∧ (∑ i, e i * a i) = x := by
  have bad : ¬ Free (Fin.cons x a) := by
    intro hh
    apply hs
    refine ⟨_,?_,hh⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact ha i
  unfold Free at bad
  push Not at bad
  obtain ⟨e,he,hr,hne⟩ := bad
  rw [Fin.sum_univ_succ] at hr
  simp only [Fin.cons_zero,Fin.cons_succ] at hr
  rcases digit (he 0) with h|h|h
  · refine ⟨fun i => e i.succ,fun i => he _,?_⟩
    rw [h,neg_one_mul] at hr
    exact (neg_add_eq_zero.mp hr).symm
  · rw [h,zero_mul,zero_add] at hr
    have ht := hf (fun i => e i.succ) (fun _ => he _) hr
    exfalso
    apply hne
    funext i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact congrFun ht i
  refine ⟨fun i => -e i.succ,fun i => by simpa using he i.succ,?_⟩
  simp only [neg_mul, sum_neg_distrib]
  rw [h,one_mul] at hr
  omega

private lemma cell_large (hn : ¬ Has S (d+1)) (hd : d ≤ 41) (hl : 31 ≤ d)
    (p : ℤ) (hp : p%2=1) (h : ∀ y ∈ S, y%32=p%32)
    (hhalf : S.card ≤ 2 * (S.filter (fun y => y%64=p%64)).card) :
    S.card ≤ 2^(d-1) := by
  let U := S.filter (fun y => y%64=p%64)
  let V := S.filter (fun y => ¬y%64=p%64)
  have hc : U.card+V.card=S.card := card_filter_add_card_filter_not _
  have h1 : 2^(d-1) = 2 * 2^(d-2) := by
    rw [show d-1=d-2+1 by omega,pow_succ']
  rw [h1]
  by_cases hh : U.card ≤ 2^(d-2)
  · change S.card ≤ 2*U.card at hhalf
    omega
  have hA : HasAff U d := by
    simpa only [show d-2+2=d by omega] using aff_basic (d-2) U (lt_of_not_ge hh)
  obtain ⟨a,ha,hd'⟩ := hA
  have hb : ∀ i, a i % (2^6) = p % (2^6) := fun i => (mem_filter.mp (ha i)).2
  have hf := Free.of_balanced hp hb (by norm_num; omega) hd'
  have hv : V.card ≤ 2^(d-4) := by
    apply charge_bound hl hd a V
    intro x hx
    obtain ⟨hxS,hx'⟩ := mem_filter.mp hx
    obtain ⟨e,he,he'⟩ := represent hn (fun i => (mem_filter.mp (ha i)).1) hf x hxS
    refine ⟨e,he,?_,he'⟩
    have hg := h x hxS
    have hw : x % 64 = (33*p)%64 := by
      rw [show 33*p=p+32+64*(p/2) by omega, Int.add_mul_emod_self_left]
      omega
    have hh' := charge_mod hp hb e 33 (by rw [he']; exact hw)
    norm_num at hh'
    exact le_abs.mpr (by omega)
  have hu : U.card ≤ 7*2^(d-4) := by
    by_contra! hU
    have ht : HasAff U (d+1) := by
      simpa only [show d-4+5=d+1 by omega] using aff_eight_pow (d-4) U hU
    obtain ⟨b,hb',hba⟩ := ht
    apply hn
    exact ⟨b,fun i => (mem_filter.mp (hb' i)).1, Free.of_balanced (k:=6) hp
      (fun i => (mem_filter.mp (hb' i)).2) (by norm_num; omega) hba⟩
  rw [show d-2=d-4+2 by omega,pow_add]
  omega

lemma Has.mono {U : Finset ℤ} (h : Has U d) (hu : U ⊆ S) : Has S d := by
  obtain ⟨a,ha,hf⟩ := h
  exact ⟨a,fun i => hu (ha i), hf⟩

theorem cell_bound (hn : ¬ Has S (d+1)) (hd : d ≤ 41) (hl : 1 ≤ d)
    (ho : ∀ x ∈ S, x%2=1) (h : ∀ x ∈ S, ∀ y ∈ S, x%32=y%32) :
    S.card ≤ 2^(d-1) := by
  by_contra! hS
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hS)
  by_cases hsmall : d ≤ 30
  · obtain ⟨a,ha,hb⟩ : HasAff S (d+1) := by
      simpa only [show d-1+2=d+1 by omega] using aff_basic (d-1) S hS
    apply hn
    exact ⟨a,ha,Free.of_balanced (k:=5) (ho v hv) (fun i => h _ (ha i) v hv)
      (by norm_num; omega) hb⟩
  let U := S.filter (fun y => y%64=v%64)
  let V := S.filter (fun y => ¬y%64=v%64)
  have hc : U.card+V.card=S.card := card_filter_add_card_filter_not _
  by_cases hb : S.card ≤ 2*U.card
  · exact hS.not_ge (cell_large hn hd (by omega) v (ho _ hv) (fun y hy => h _ hy v hv) hb)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨hpS,hpv⟩ := mem_filter.mp hp
  have hu : V ⊆ S.filter (fun y => y%64=p%64) := by
    intro y hy
    obtain ⟨hyS,hyv⟩ := mem_filter.mp hy
    have h₁ := h y hyS v hv
    have h₂ := h p hpS v hv
    exact mem_filter.mpr ⟨hyS,by omega⟩
  have hh := card_le_card hu
  exact hS.not_ge (cell_large hn hd (by omega) p (ho _ hpS) (fun y hy => h _ hy p hpS)
    (by omega))

theorem signed_odd_bound (hn : ¬ Has S (d+1)) (hd : d ≤ 41) (hl : 1 ≤ d)
    (ho : ∀ x ∈ S, x%4=1) : S.card ≤ 8 * 2^(d-1) := by
  by_contra! hS
  let f := fun x : ℤ => (x % 32).toNat / 4
  obtain ⟨u,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := range 8) (f := f) (n:=2^(d-1))
    (by intro x _; rw [mem_range]; unfold f; omega) (by simpa using hS)
  apply hc.not_ge
  refine cell_bound (fun h => hn (h.mono (filter_subset _ _))) hd hl ?_ ?_
  · intro x hx
    have := ho _ (mem_filter.mp hx).1
    omega
  · intro x hx y hy
    obtain ⟨hxS,hx'⟩ := mem_filter.mp hx
    obtain ⟨hyS,hy'⟩ := mem_filter.mp hy
    have h₁ := ho _ hxS
    have h₂ := ho _ hyS
    unfold f at hx' hy'
    omega

end Astra963.Near
