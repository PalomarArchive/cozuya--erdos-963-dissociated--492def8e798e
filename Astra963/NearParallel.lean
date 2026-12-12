module

public import Astra963.NearPhase

/-! In a proportional pair of first roundings, the primitive condition
at the larger label forces a nonzero integer cross difference. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

variable {o : Kind} {S : Finset ℕ} {x y : ℕ} {q s k j : ℤ} {r L : ℝ}

lemma parallel.reduce (h : parallel x q y s) (hy : 0 < y) :
    (den y x:ℤ)*s = (den x y:ℤ)*q := by
  have hg := Nat.gcd_pos_of_pos_right x hy
  apply mul_left_cancel₀ (show (x.gcd y:ℤ) ≠ 0 by omega)
  rw [← mul_assoc,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,gcd_num,gcd_den]
  exact h

lemma reduce_dvd (hy : 0 < y) (h : (den y x:ℤ)*s = (den x y:ℤ)*q) :
    (den x y:ℤ) ∣ s := by
  have hd : (den x y:ℤ) ∣ (den y x:ℤ)*s := ⟨q,h⟩
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
  exact Int.natCast_dvd.mpr ((den_coprime x hy).symm.dvd_of_dvd_mul_left hd)

lemma parallel.phase_eq (h : parallel x q y s) (hy : 0 < y) (L : ℝ) (t : Plane) :
    (den x y:ℝ) * phase L x q t = (den y x:ℝ) * phase L y s t := by
  have he : (x:ℝ)*den x y = (y:ℝ)*den y x := by exact_mod_cast den_cross x y
  have he' : (den y x:ℝ)*s = (den x y:ℝ)*q := by exact_mod_cast h.reduce hy
  unfold phase
  rw [← mul_div_assoc,← mul_div_assoc]
  congr 1
  linear_combination t.1 * he - t.2 * he'

private lemma different (hxy : x < y) (hx : 0 < x)
    (hm : y ∈ S) (h : parallel x q y s) (hj : o.ok j)
    (hc : common (o.sieve S) y s j = 1) (k : ℤ) :
    (den y x:ℤ)*j - (den x y:ℤ)*k ≠ 0 := by
  intro hz
  have hy := hx.trans hxy
  have hb : 1 < den x y := lt_of_le_of_lt (den_pos y hx) (den_lt hxy)
  have hd : den x y ∣ y := ⟨x.gcd y,by rw [mul_comm, gcd_den]⟩
  exact prim_excludes hm hy hj hc hb hd (reduce_dvd hy (h.reduce hy))
    (reduce_dvd hy (sub_eq_zero.mp hz))

private lemma small_grid {a b C v w : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b)
    (hc : C ≤ 2) (hr : 0 ≤ r) (he : b*v = a*w)
    (hk : k ∈ box (C*r) (C*v)) (hj : j ∈ box (C*r) (C*w))
    (hne : 1 ≤ |a*(j:ℝ)-b*(k:ℝ)|) :
    1/b ≤ 4*r := by
  rw [div_le_iff₀ hb]
  have h₁ : |a*(C*w-j)| ≤ a*(C*r) := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (box_err hj) ha
  have h₂ : |b*(C*v-k)| ≤ b*(C*r) := by
    rw [abs_mul,abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (box_err hk) hb.le
  have h₀ : 1 ≤ (b+a)*(C*r) := by
    rw [show a*(j:ℝ) - b*(k:ℝ) = b*(C*v-k)-a*(C*w-j) by linear_combination -C*he] at hne
    rw [add_mul]
    exact hne.trans ((abs_sub _ _).trans (add_le_add h₂ h₁))
  have h₃ : C*r ≤ 2*r := mul_le_mul_of_nonneg_right hc hr
  linarith only [h₀,mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ b+a),
    mul_le_mul_of_nonneg_right hab hr]

lemma simultaneous (hx : 0 < x) (hxy : x < y) (hm : y ∈ S) (h : parallel x q y s)
    (hr : 0 ≤ r) (t : Plane) (hu : B o S L r x q t ≠ 0) (hv : B o S L r y s t ≠ 0) :
    1/(den x y:ℝ) ≤ 4*r := by
  have hn (a : Finset ℤ) (ha : (a.card:ℝ) ≠ 0) : a.Nonempty :=
    card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast ha))
  obtain ⟨k,hk⟩ := hn (hits o S x q r (phase L x q t)) hu
  obtain ⟨j,hj⟩ := hn (hits o S y s r (phase L y s t)) hv
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  obtain ⟨hj,ho⟩ := mem_filter.mp hj
  have hd := Int.one_le_abs (different hxy hx hm h ho hc k)
  exact small_grid (by positivity) (by exact_mod_cast den_pos x (hx.trans hxy))
    (by exact_mod_cast den_le hxy.le) (by exact_mod_cast o.step_le) hr
    (h.phase_eq (hx.trans hxy) L t) (mem_filter.mp (mem_filter.mp hk).1).1 hj
    (by exact_mod_cast hd)

lemma av_BB_par (hx : 0 < x) (hxy : x < y) (hm : y ∈ S) (h : parallel x q y s)
    (hL : 0 < L) (hr : 0 ≤ r) (hu : 2*r ≤ 1) :
    av (fun t => B o S L r x q t * B o S L r y s t) ≤ 3*(2*r)^2 := by
  by_cases hc : 1/(den x y:ℝ) ≤ 4*r
  · apply (av_BB_grid o S x q s hL (hx.trans hxy) hr hu).trans
    nlinarith [mul_le_mul_of_nonneg_right hc hr]
  have hz (t) : B o S L r x q t * B o S L r y s t = 0 := by
    by_contra hne
    exact hc (simultaneous hx hxy hm h hr t (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
  simp_rw [hz,av_const]
  positivity

end Astra963.Near
