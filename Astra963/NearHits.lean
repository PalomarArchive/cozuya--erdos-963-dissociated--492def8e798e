module

public import Astra963.NearPrimes

/-! Counting the primitive second roundings in one slot. The normalized
second phase z has period one before the sieve. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {o : Kind} {S : Finset ℕ} {x e : ℕ} {q k : ℤ} {r z : ℝ}

lemma box_card_dvd (he : 0 < e) (hr : 0 ≤ r) (z : ℝ) :
    (((box r z).filter ((e:ℤ) ∣ ·)).card:ℝ) = W (r/e) (z/e) := by
  have hm (j : ℤ) : (e:ℤ)*j ∈ box r z ↔ j ∈ box (r/e) (z/e) := by
    rw [mem_box,mem_box]
    push_cast
    rw [← sub_div,← add_div,div_lt_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_comm (e:ℝ)]
  rw [← box_card (by positivity : 0 ≤ r/e)]
  congr 1
  symm
  apply card_bij (fun j _ => (e:ℤ)*j)
  · exact fun j hj => mem_filter.mpr ⟨(hm j).mpr hj,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ (by omega) h
  intro j hj
  obtain ⟨hj,⟨i,rfl⟩⟩ := mem_filter.mp hj
  exact ⟨i,(hm i).mp hj,rfl⟩

def slot (o : Kind) (r z : ℝ) := (box (o.step*r) (o.step*z)).filter o.ok

def hits (o : Kind) (S : Finset ℕ) (x : ℕ) (q : ℤ) (r z : ℝ) :=
  (slot o r z).filter (fun k => common (o.sieve S) x q k = 1)

def hit (o : Kind) (S : Finset ℕ) (x : ℕ) (q : ℤ) (r z : ℝ) : ℝ :=
  (hits o S x q r z).card

def shifted (o : Kind) (e : ℕ) (z : ℝ) := z/e - o.off/(o.step:ℝ)

private def code (o : Kind) (e : ℕ) (j : ℤ) := (e:ℤ)*((o.step:ℤ)*j+o.off)

private lemma code_iff (o : Kind) (he : 0 < e) (r z : ℝ) (j : ℤ) :
    code o e j ∈ box (o.step*r) (o.step*z) ↔ j ∈ box (r/e) (shifted o e z) := by
  have hs := o.step_pos
  rw [mem_box,mem_box]
  unfold shifted code
  push_cast
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> field_simp <;> linarith
  rintro ⟨h₁,h₂⟩
  field_simp at h₁ h₂
  constructor <;> linarith

private lemma code_ok_iff (ho : o = Kind.last ∨ e%2=1) (j : ℤ) :
    o.ok ((e:ℤ)*j) ↔ ∃ i : ℤ, (o.step:ℤ)*i+o.off=j := by
  cases o with
  | last => simp [Kind.ok,Kind.step,Kind.off]
  | early =>
    have he : (e:ℤ)%2 = 1 := by simp at ho; omega
    simp only [Kind.ok,Int.mul_emod (e:ℤ),he,Kind.step,Kind.off]
    constructor
    · intro h
      norm_num at h
      exact ⟨j/2,by norm_num; omega⟩
    rintro ⟨i,hi⟩
    right
    norm_num at *
    omega

lemma slot_dvd (ho : o = Kind.last ∨ e%2=1) (he : 0 < e) (hr : 0 ≤ r) (z : ℝ) :
    (((slot o r z).filter ((e:ℤ) ∣ ·)).card:ℝ) = W (r/e) (shifted o e z) := by
  rw [← box_card (by positivity : 0 ≤ r/e)]
  congr 1
  symm
  apply card_bij (fun j _ => code o e j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(code_iff o he r z j).mpr hj,
      (code_ok_iff ho _).mpr ⟨j,rfl⟩⟩,dvd_mul_right _ _⟩
  · intro i _ j _ h
    have hs := o.step_pos
    exact mul_left_cancel₀ (by omega : (o.step:ℤ) ≠ 0) (add_right_cancel
      (mul_left_cancel₀ (by omega : (e:ℤ) ≠ 0) h))
  intro k hk
  obtain ⟨hk,⟨j,rfl⟩⟩ := mem_filter.mp hk
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  obtain ⟨i,rfl⟩ := (code_ok_iff ho j).mp h₂
  exact ⟨i,(code_iff o he r z i).mp h₁,rfl⟩

lemma slot_card (o : Kind) (hr : 0 ≤ r) (z : ℝ) :
    ((slot o r z).card:ℝ) = W r (z - o.off/(o.step:ℝ)) := by
  simpa [shifted] using slot_dvd (o:=o) (e:=1) (Or.inr rfl) (by decide) hr z

lemma hit_nn (o S x q r z) : 0 ≤ hit o S x q r z := Nat.cast_nonneg _

lemma hit_le (o S x q) (hr : 0 ≤ r) (z : ℝ) :
    hit o S x q r z ≤ W r (z - o.off/(o.step:ℝ)) := by
  rw [← slot_card o hr z]
  unfold hit hits
  exact_mod_cast card_filter_le _ _

lemma hit_one (o S x q) (hr : 0 ≤ r) (hu : 2*r ≤ 1) (z : ℝ) : hit o S x q r z ≤ 1 :=
  (hit_le o S x q hr z).trans (W_one hu _)

lemma Bd.hit {α : Type} (o S x q) (hr : 0 ≤ r) (hu : 2*r ≤ 1) (f : α → ℝ) :
    Bd (fun t => Near.hit o S x q r (f t)) :=
  Bd.of_bounds (fun _ => hit_nn ..) (fun _ => hit_one o S x q hr hu _)

lemma hit_expand (o S x q) (hr : 0 ≤ r) (z : ℝ) :
    hit o S x q r z = ∑ e ∈ (o.sieve S).divisors,
      if e ∣ x ∧ (e:ℤ) ∣ q then mu e * W (r/e) (shifted o e z) else 0 := by
  unfold hit hits
  rw [← sum_boole]
  simp_rw [prim_indicator (o.nz S)]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hd := (Nat.mem_divisors.mp he).1
  rw [← slot_dvd (Kind.sieve_odd hd) (Nat.pos_of_mem_divisors he) hr z]
  by_cases h : e ∣ x ∧ (e:ℤ) ∣ q
  · simp only [h.1,h.2,true_and,ite_true]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp [← and_assoc,h]

end Astra963.Near
