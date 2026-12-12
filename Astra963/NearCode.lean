module

public import Astra963.NearTriple

/-! A positive integer linear functional separating a finite set of
terminal candidates. Its base only has to dominate the last two digits. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

def encode (N : ℤ) (p : Point) : ℤ := N*(N*(p.1:ℤ)+p.2.1)+p.2.2

private lemma one_digit {N x y r s : ℤ} (hr : -N < 2*r ∧ 2*r < N)
    (hs : -N < 2*s ∧ 2*s < N) (h : N*x+r=N*y+s) : x=y ∧ r=s := by
  have hp : 0 ≤ N := by omega
  rcases lt_trichotomy x y with hh|hh|hh
  · have ht := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) hp
    rw [mul_add,mul_one] at ht
    omega
  · subst x; omega
  have ht := mul_le_mul_of_nonneg_left (show y+1 ≤ x by omega) hp
  rw [mul_add,mul_one] at ht
  omega

private lemma positive_digit {N x r : ℤ} (hr : -N < 2*r ∧ 2*r < N) (hx : 0 < x) :
    0 < N*x+r := by
  have hp : 0 ≤ N := by omega
  have hm := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ x by omega) hp
  omega

lemma choose_code (U : Finset Point) (hu : ∀ p ∈ U, 0 < p.1) :
    ∃ N : ℤ, (∀ p ∈ U, 0 < encode N p) ∧ Set.InjOn (encode N) ↑U := by
  let d (p : Point) := p.2.1.natAbs + p.2.2.natAbs
  let N : ℤ := 2*((U.sup d:ℕ):ℤ)+1
  have hd (p) (hp : p ∈ U) :
      (-N < 2*p.2.1 ∧ 2*p.2.1 < N) ∧ (-N < 2*p.2.2 ∧ 2*p.2.2 < N) := by
    have h : p.2.1.natAbs + p.2.2.natAbs ≤ U.sup d := le_sup (f:=d) hp
    unfold N
    omega
  refine ⟨N,?_,?_⟩
  · intro p hp
    exact positive_digit (hd p hp).2 (positive_digit (hd p hp).1 (by exact_mod_cast hu p hp))
  rintro ⟨x,q,k⟩ hp ⟨y,r,l⟩ hu h
  obtain ⟨h₁,h₂⟩ := one_digit (hd _ hp).2 (hd _ hu).2 h
  obtain ⟨h₃,h₄⟩ := one_digit (hd _ hp).1 (hd _ hu).1 h₁
  have hxy : x=y := by exact_mod_cast h₃
  change q=r at h₄
  change k=l at h₂
  rw [hxy,h₄,h₂]

lemma encode_zero {ι : Type} [Fintype ι] {p : ι → Point} {N : ℤ} {e : ι → ℤ}
    (hf : Free (fun i => encode N (p i))) (he : ∀ i, |e i| ≤ 1)
    (hx : ∑ i, e i * ((p i).1:ℤ) = 0) (hq : ∑ i, e i * (p i).2.1 = 0)
    (hk : ∑ i, e i * (p i).2.2 = 0) : e = 0 := by
  apply hf e he
  have hh (i) : e i * encode N (p i) = N*(N*(e i*((p i).1:ℤ)) + e i*(p i).2.1) +
      e i*(p i).2.2 := by unfold encode; ring
  simp only [hh,sum_add_distrib,← mul_sum,hx,hq,hk,mul_zero,zero_add]

variable {S : Finset ℕ} {H J j : ℕ} {a : State}

lemma pick_terminal (hs : Setup j S) (hH : 0 < H) (hj : 0 < J)
    (hc : fee .last S H J a < 1) :
    ∃ (N : ℤ) (p : Fin 3 → Point) (h : Fin 3 → ℝ),
      (∀ i, 0 ≤ h i ∧ p i ∈ pool .last S H a (h i)) ∧
      Free (fun i => encode N (p i)) ∧ (∑ i, h i) ≤ fee .last S H J a := by
  obtain ⟨N,hp,hi⟩ := choose_code (pool .last S H a 1)
    (fun p hp => hs.pos _ (mem_sigma.mp hp).1)
  exact ⟨N,three_from_mesh (pool_mono hs _ hH a) hj hp hi hc⟩

lemma pick_early (hs : Setup j S) (hH : 0 < H) (hj : 0 < J)
    (hc : fee .early S H J a < 1) :
    ∃ p, p ∈ pool .early S H a (fee .early S H J a) := by
  rw [fee_early] at hc ⊢
  exact card_pos.mp (price_enough (pool_mono hs _ hH a) hj hc)

end Astra963.Near
