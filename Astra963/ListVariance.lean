module

public import Astra963.LiftSample

/-! A variance bound uniform in the actual height of the inputs. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace Astra963.Grid
noncomputable section

private theorem cross_den {x y : ℕ} :
    den x y * x = den y x * y := by
  by_cases hx : x = 0
  · simp [den,hx]
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hx))
  rw [← mul_assoc, ← mul_assoc,den,den,Nat.gcd_comm y x,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right x y), Nat.mul_div_cancel' (Nat.gcd_dvd_left x y),
    mul_comm]

private theorem den_card {y : ℕ} (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x ∧ x ≤ y)
    {b : ℕ} (hb : 0 < b) :
    (S.filter (fun x => den x y = b)).card ≤ b := by
  apply le_trans _ (show (Icc 1 b).card ≤ b by simp)
  apply card_le_card_of_injOn (fun x => den y x)
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    obtain ⟨hx₀,hx₁⟩ := hS x hx
    exact mem_Icc.mpr ⟨den_pos hx₀,by
      change x / y.gcd x ≤ b
      rw [← hb, den, Nat.gcd_comm y x]
      exact Nat.div_le_div_right hx₁⟩
  · intro x hx z hz he
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp hz).2
    apply Nat.eq_of_mul_eq_mul_left hb
    change den y x = den y z at he
    calc
      b*x = den y x * y := by rw [← u,cross_den]
      _ = den y z * y := by rw [he]
      _ = b*z := by rw [← v, cross_den]

theorem den_sum {y : ℕ} (hy : 0 < y) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 0 < x ∧ x ≤ y) :
    (∑ x ∈ S, (1/(den x y:ℝ))^3) ≤ 2 := by
  have hd : ∀ x ∈ S, den x y ∈ Icc 1 y :=
    fun _ _ => mem_Icc.mpr ⟨den_pos hy, Nat.div_le_self _ _⟩
  rw [← sum_fiberwise_of_maps_to' hd (fun z => (1/(z:ℝ))^3)]
  let f := fun i : ℕ => -2/(i:ℝ)
  calc
    _ ≤ ∑ b ∈ Icc 1 y, (f (b+1) - f b) := by
      apply sum_le_sum
      intro b hb
      have hb' := (mem_Icc.mp hb).1
      have hx : 1 ≤ (b:ℝ) := by exact_mod_cast hb'
      have hy' : 0 < (b:ℝ) := by linarith
      rw [sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right
        (show (((S.filter (fun x => den x y = b)).card):ℝ) ≤ b by
          exact_mod_cast den_card S hS hb') (by positivity))
      unfold f
      push_cast
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [sum_Icc_sub hy]
      simp only [f, Nat.cast_one, div_one]
      linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0)
        (Nat.cast_nonneg (α:=ℝ) (y+1))]

private theorem triangle_bound (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x)
    {s : ℕ} (hs : 0 < s) {a : ℝ} (ha : 0 ≤ a) (C : ℕ → ℕ → ℝ)
    (sym : ∀ x y, C x y = C y x)
    (hc : ∀ x ∈ S, ∀ y ∈ S, C x y ≤
        a * (1/(4*(s:ℝ)) + (S.card:ℝ)/(8*s)*(1/(den x y:ℝ))^3)) :
    (∑ x ∈ S, ∑ y ∈ S, C x y) ≤ (S.card:ℝ)^2 * a / s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  let F := fun x y => if x ≤ y then
      a * (1/(4*(s:ℝ)) + (S.card:ℝ)/(8*s)*(1/(den x y:ℝ))^3) else 0
  have hF : ∀ x y, 0 ≤ F x y := by intro x y; unfold F; split <;> positivity
  have h₁ : ∀ y ∈ S, (∑ x ∈ S, F x y) ≤ S.card*a/(2*(s:ℝ)) := by
    intro y hy
    let T := S.filter (fun x => x ≤ y)
    have ht := den_sum (hS y hy) T (by
      intro x hx
      obtain ⟨hm,hl⟩ := mem_filter.mp hx
      exact ⟨hS x hm,hl⟩)
    unfold F
    rw [← sum_filter, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    apply le_trans (b :=
      a * ((S.card:ℝ)*(1/(4*(s:ℝ))) + (S.card:ℝ)/(8*s)*2))
    · exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le S (fun x => x ≤ y))) (by positivity))
        (mul_le_mul_of_nonneg_left ht (by positivity))) ha
    · apply le_of_eq
      ring
  have h₂ : (∑ y ∈ S, ∑ x ∈ S, F x y) ≤ S.card*(S.card*a/(2*(s:ℝ))) := by
    convert sum_le_sum h₁ using 1
    rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (F x y + F y x) := by
      refine sum_le_sum (fun x hx => sum_le_sum (fun y hy => ?_))
      rcases le_total x y with h|h
      · apply le_add_of_le_of_nonneg _ (hF y x)
        simpa only [F,ite_eq_left h] using hc x hx y hy
      · apply le_add_of_nonneg_of_le (hF x y)
        rw [sym]
        simpa only [F,ite_eq_left h] using hc y hy x hx
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm]
      apply le_trans (add_le_add h₂ h₂)
      apply le_of_eq
      ring


variable {P p : ℕ} [NeZero P] [Fact p.Prime]

def loss (S : Finset ℕ) (s : ℕ) (W : Finset (ZMod p)) (z : Three P × Coeff p) : ℝ :=
  (∑ x ∈ S, (seen s W z x - mu s W)) ^ 2 / ((S.card:ℝ)*mu s W) ^ 2

theorem loss_le (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) {s L : ℕ}
    (hs : 0 < s) (hL : 0 < L) (W : Finset (ZMod p)) (hW : p ≤ 2*(s*L)*W.card)
    (h₁ : ∀ x ∈ S, s*x ∣ P) (hp : P*P < p) (hm : 65536*L*s^12 ≤ S.card) :
    (𝔼 z : Three P × Coeff p, loss S s W z) ≤ 1 / (s:ℝ) := by
  have hv : 0 < S.card := lt_of_lt_of_le (by positivity) hm
  have hp₀ := (Fact.out : p.Prime).pos
  have hw : 0 < W.card := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hW; omega)
  have hm₀ : 0 < mu s W := by unfold mu dens; positivity
  simp only [loss, ← expect_div]
  rw [div_le_iff₀ (by positivity)]
  let C := fun x y => 𝔼 z : Three P × Coeff p, (seen s W z x - mu s W) *
    (seen s W z y - mu s W)
  have sym : ∀ x y, C x y = C y x := by
    intro x y
    simp only [C,mul_comm (seen s W _ x - _)]
  have hv' := triangle_bound S hS hs (sq_nonneg (mu s W)) C sym
    (fun x hx y hy => covariance hs hL W hW (hS x hx) (hS y hy) (h₁ x hx) (h₁ y hy) hp hm)
  apply le_trans _ (hv'.trans (by apply le_of_eq; ring))
  simp only [sq, sum_mul_sum, expect_sum_comm, C,le_refl]

omit [NeZero P] in
theorem loss_small (S : Finset ℕ) {s L : ℕ} (hs : 0 < s) (hL : 0 < L)
    (W : Finset (ZMod p)) (hW : p ≤ 2*(s*L)*W.card)
    (hm : 65536*L*s^12 ≤ S.card) (z : Three P × Coeff p)
    (hz : loss S s W z < 1) : ∃ x ∈ S, seen s W z x ≠ 0 := by
  have hv : 0 < S.card := lt_of_lt_of_le (by positivity) hm
  have hp₀ := (Fact.out : p.Prime).pos
  have hw : 0 < W.card := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hW; omega)
  have hm₀ : 0 < mu s W := by unfold mu dens; positivity
  by_contra! h
  have hh : (∑ x ∈ S, (seen s W z x - mu s W)) = -((S.card:ℝ)*mu s W) := by
    rw [sum_sub_distrib,sum_eq_zero h,sum_const,nsmul_eq_mul,zero_sub]
  rw [loss,hh,neg_sq, div_self (by positivity)] at hz
  exact lt_irrefl _ hz

theorem simultaneous {I : Type} [Fintype I] (S : I → Finset ℕ) (s L c : I → ℕ)
    (hS : ∀ i, ∀ x ∈ S i, 0 < x) (hs : ∀ i, 0 < s i)
    (hc : ∀ i, c i < L i) (hm : ∀ i, 65536*L i*(s i)^12 ≤ (S i).card)
    (hsum : (∑ i, 1/(s i:ℝ)) < 1) (hP : ∀ i, ∀ x ∈ S i, s i*x ∣ P)
    (hp : P*P < p) (hp' : ∀ i, s i*L i ≤ p) :
    ∃ z : Three P × Coeff p, ∀ i, ∃ x ∈ S i, seen (s i) (target p (L i) (c i) (s i)) z x ≠ 0 := by
  let W := fun i => target p (L i) (c i) (s i)
  have hW : ∀ i, p ≤ 2*(s i*L i)*(W i).card :=
    fun i => target_size (hc i) (hs i) (hp' i)
  have hL : ∀ i, 0 < L i := fun i => lt_of_le_of_lt (Nat.zero_le _) (hc i)
  let f := fun (z : Three P × Coeff p) i => loss (S i) (s i) (W i) z
  have ht : (𝔼 z, ∑ i, f z i) < 1 := by
    rw [expect_sum_comm]
    exact lt_of_le_of_lt
      (sum_le_sum (fun i _ => loss_le (S i) (hS i) (hs i) (hL i) (W i) (hW i)
        (hP i) hp (hm i))) hsum
  obtain ⟨z,_,hz⟩ := exists_lt_of_expect_lt univ_nonempty ht
  refine ⟨z,fun i => loss_small (S i) (hs i) (hL i) (W i) (hW i) (hm i) z ?_⟩
  exact lt_of_le_of_lt (single_le_sum (f:=f z)
    (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)) hz

end
end Astra963.Grid
