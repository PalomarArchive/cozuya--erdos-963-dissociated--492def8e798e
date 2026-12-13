module

public import Astra963.Grid
public import Astra963.Sample

/-! Three preliminary coordinates and an independent linear measurement
over a prime field. No limiting distributions are used. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace Astra963.Grid
noncomputable section

theorem avg_pair {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← expect_product univ univ f, univ_product_univ]

private theorem avg_surjective {A B : Type} [Fintype A] [Fintype B]
    [AddGroup A] [AddGroup B] (L : A → B) (hL : Function.Surjective L)
    (hm : ∀ x y, L (x+y) = L x + L y) (f : B → ℝ) :
    (𝔼 x, f (L x)) = 𝔼 y, f y := by
  have h1 : ∀ y, (𝔼 x, f (L x + y)) = 𝔼 x, f (L x) := by
    intro y
    obtain ⟨v,rfl⟩ := hL y
    apply Fintype.expect_equiv (Equiv.addRight v)
    intro x
    exact congrArg f (hm x v).symm
  have h2 : ∀ x, (𝔼 y, f (L x + y)) = 𝔼 y, f y := by
    intro x
    exact Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun _ => rfl)
  have he := expect_comm univ univ (fun x y => f (L x + y))
  simp only [h1,h2,Fintype.expect_const] at he
  exact he.symm

abbrev Three (P : ℕ) := ZMod P × ZMod P × ZMod P
abbrev Coeff (p : ℕ) := ZMod p × (Fin 3 → ZMod p)

def slot {P : ℕ} (u : Three P) : Fin 3 → ZMod P :=
  ![u.1,u.2.1,u.2.2]

variable {P p : ℕ} [Fact p.Prime]

def measureRow (u : Three P) (v : Coeff p) (x : ℕ) : ZMod p :=
  v.1 * (x:ZMod p) + ∑ j : Fin 3, v.2 j * res (slot u j) x

private theorem row_add (u : Three P) (x : ℕ) (v w : Coeff p) :
    measureRow u (v+w) x = measureRow u v x + measureRow u w x := by
  simp only [measureRow, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
  ring

private theorem row_special (u : Three P) (x : ℕ) (j : Fin 3) (a b : ZMod p) :
    measureRow u (a,fun k => if j = k then b else 0) x =
      a*x + b*res (slot u j) x := by
  simp [measureRow, ite_mul]

def tick (W : Finset (ZMod p)) (z : ZMod p) : ℝ := if z ∈ W then 1 else 0
def dens (W : Finset (ZMod p)) : ℝ := W.card / (p:ℝ)

omit [Fact p.Prime] in
theorem dens_nn (W : Finset (ZMod p)) : 0 ≤ dens W := by
  unfold dens; positivity

private theorem tick_avg (W : Finset (ZMod p)) : (𝔼 z, tick W z) = dens W := by
  rw [expect_eq_sum_div_card]
  simp [tick,dens,ZMod.card]

private theorem row_avg (u : Three P) (W : Finset (ZMod p)) {x : ℕ}
    (hx : 0 < x) (hx' : x < p) :
    (𝔼 v, tick W (measureRow u v x)) = dens W := by
  refine (avg_surjective (fun v => measureRow u v x) ?_ (row_add u x) (tick W)).trans
    (tick_avg W)
  have h : (x:ZMod p) ≠ 0 := by
    intro hz
    have hh := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hx', ZMod.val_zero] at hh
    omega
  intro z
  refine ⟨(z/x,fun _ => 0), ?_⟩
  simp [measureRow,div_mul_cancel₀ _ h]

private theorem row_indep (u : Three P) (W : Finset (ZMod p)) {x y : ℕ}
    (j : Fin 3)
    (hne : (x : ZMod p) * res (slot u j) y ≠ (y : ZMod p) * res (slot u j) x) :
    (𝔼 v, tick W (measureRow u v x) * tick W (measureRow u v y)) = dens W ^ 2 := by
  let L := fun v : Coeff p => (measureRow u v x,measureRow u v y)
  let g := fun z : Draw p => tick W z.1 * tick W z.2
  have hL : Function.Surjective L := by
    let a := (res (slot u j) x : ZMod p)
    let b := (res (slot u j) y : ZMod p)
    let t := fun z : Draw p => (z.1*x+z.2*a,z.1*y+z.2*b)
    have hi : Function.Injective t := by
      rintro ⟨z,w⟩ ⟨z',w'⟩ h
      simp only [t, Prod.mk.injEq] at h
      have he : (x:ZMod p)*b-y*a ≠ 0 := sub_ne_zero.mpr hne
      have hz : z = z' := by
        apply mul_right_cancel₀ he
        linear_combination b*h.1 - a*h.2
      have hw : w = w' := by
        apply mul_right_cancel₀ he
        linear_combination (x:ZMod p)*h.2 - (y:ZMod p)*h.1
      exact Prod.ext hz hw
    intro z
    obtain ⟨⟨c,d⟩,he⟩ := (Finite.injective_iff_bijective.mp hi).surjective z
    refine ⟨(c, fun k => if j=k then d else 0), ?_⟩
    simp only [L,row_special]
    exact he
  have hm (v w) : L (v+w) = L v + L w :=
    Prod.ext (row_add u _ v w) (row_add u _ v w)
  apply (avg_surjective L hL hm g).trans
  rw [avg_pair]
  simp only [g, ← mul_expect, tick_avg, ← expect_mul, sq]


variable [NeZero P]

def cube (f : ZMod P → ℝ) (u : Three P) := f u.1 * f u.2.1 * f u.2.2

omit [NeZero P] in
theorem cube_mul (f g : ZMod P → ℝ) (u : Three P) :
    cube f u * cube g u = cube (fun z => f z * g z) u := by
  unfold cube; ring

theorem cube_avg (f : ZMod P → ℝ) : (𝔼 u : Three P, cube f u) = (𝔼 z, f z)^3 := by
  rw [avg_pair]
  simp only [avg_pair (A:=ZMod P) (B:=ZMod P), cube, ← mul_expect, ← expect_mul]
  ring

def seen (s : ℕ) (W : Finset (ZMod p)) (z : Three P × Coeff p) (x : ℕ) :=
  cube (fun a => hit s a x) z.1 * tick W (measureRow z.1 z.2 x)

theorem seen_avg (W : Finset (ZMod p)) {s x : ℕ} (hs : 0 < s)
    (hd : s*x ∣ P) (hx : 0 < x) (hp : P*P < p) :
    (𝔼 z : Three P × Coeff p, seen s W z x) = (1/(s:ℝ))^3 * dens W := by
  have hx' : x < p :=
    ((Nat.le_mul_of_pos_left _ hs).trans (Nat.le_of_dvd (NeZero.pos P) hd)).trans_lt
    ((Nat.le_mul_of_pos_left _ (NeZero.pos P)).trans_lt hp)
  rw [avg_pair]
  simp only [seen, ← mul_expect, row_avg _ _ hx hx', ← expect_mul, cube_avg, hit_avg hs hd]

private theorem pair_bound (W : Finset (ZMod p)) (u : Three P)
    {x y : ℕ} (hx : 0 < x) (hx' : x ≤ P) (hy' : y ≤ P) (hp : P*P < p) :
    (𝔼 v, tick W (measureRow u v x) * tick W (measureRow u v y)) ≤
      dens W ^ 2 + cube (fun a => aligned a x y) u * dens W := by
  have hnn := dens_nn W
  by_cases h : ∀ j : Fin 3, y * res (slot u j) x = x * res (slot u j) y
  · have ha : cube (fun a => aligned a x y) u = 1 := by
      have h₀ : y * res u.1 x = x * res u.1 y := h 0
      have h₁ : y * res u.2.1 x = x * res u.2.1 y := h 1
      have h₂ : y * res u.2.2 x = x * res u.2.2 y := h 2
      simp [cube,aligned,h₀,h₁,h₂]
    rw [ha,one_mul]
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg (dens W)))
    apply le_trans _ (row_avg u W hx (hx'.trans_lt
      ((Nat.le_mul_of_pos_left _ (NeZero.pos P)).trans_lt hp))).le
    apply expect_le_expect
    intro v _
    unfold tick
    split_ifs <;> norm_num
  push Not at h
  obtain ⟨j,h⟩ := h
  have h₀ : (x:ZMod p) * res (slot u j) y ≠ (y:ZMod p) * res (slot u j) x := by
    intro he
    have h₁ : x * res (slot u j) y < p :=
      (Nat.mul_le_mul hx' (ZMod.val_lt _).le).trans_lt hp
    have h₂ : y * res (slot u j) x < p :=
      (Nat.mul_le_mul hy' (ZMod.val_lt _).le).trans_lt hp
    rw [← Nat.cast_mul, ← Nat.cast_mul] at he
    have hc := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt h₁,ZMod.val_natCast_of_lt h₂] at hc
    exact h hc.symm
  rw [row_indep _ _ _ h₀]
  apply le_add_of_nonneg_right
  have hz : ∀ w : ZMod P, 0 ≤ aligned w x y := by intro w; unfold aligned; split <;> norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (hz _) (hz _)) (hz _)) hnn

theorem seen_second (W : Finset (ZMod p)) {s x y : ℕ} (hs : 0 < s)
    (hx : 0 < x) (hy : 0 < y) (h₁ : s*x ∣ P) (h₂ : s*y ∣ P) (hp : P*P < p) :
    (𝔼 z : Three P × Coeff p, seen s W z x * seen s W z y) ≤
      ((1/(s:ℝ)+1/(den x y:ℝ))*(1/s))^3 * dens W^2 +
        (1/(den x y:ℝ)*(1/s))^3 * dens W := by
  have hx' := (Nat.le_mul_of_pos_left _ hs).trans (Nat.le_of_dvd (NeZero.pos P) h₁)
  have hy' := (Nat.le_mul_of_pos_left _ hs).trans (Nat.le_of_dvd (NeZero.pos P) h₂)
  let G := fun a : ZMod P => hit s a x * hit s a y
  let H := fun a : ZMod P => G a * aligned a x y
  rw [avg_pair]
  calc
    _ ≤ 𝔼 u : Three P, (cube G u * dens W ^ 2 + cube H u * dens W) := by
      apply expect_le_expect
      intro u _
      have hG : ∀ a, 0 ≤ G a := fun _ => mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _)
      have hG' : 0 ≤ cube G u := mul_nonneg (mul_nonneg (hG _) (hG _)) (hG _)
      apply le_trans _ (le_of_eq (show
          cube G u * (dens W ^ 2 + cube (fun a => aligned a x y) u * dens W) =
          cube G u * dens W ^ 2 + cube H u * dens W by
            rw [mul_add, ← mul_assoc, cube_mul]))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_bound W u hx hx' hy' hp) hG')
      rw [mul_expect]
      apply expect_le_expect
      intro v _
      simp only [seen, G, ← cube_mul]
      exact (mul_mul_mul_comm _ _ _ _).le
    _ ≤ _ := by
      rw [expect_add_distrib, ← expect_mul, ← expect_mul, cube_avg, cube_avg]
      have hG : 0 ≤ 𝔼 a, G a :=
        expect_nonneg (fun _ _ => mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _))
      have hH : 0 ≤ 𝔼 a, H a := by
        apply expect_nonneg
        intro a _
        have ha : 0 ≤ aligned a x y := by unfold aligned; split <;> norm_num
        exact mul_nonneg (mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _)) ha
      exact add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG (joint_hit hs hy h₂) _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH (joint_line hs hy h₂) _) (dens_nn W))


/-- An elementary estimate for the normalized error in the second moment. -/
private theorem normalize {s d a t L m : ℝ} (hs : 1 ≤ s) (ha : a = 1/s)
    (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) (hL : 1 ≤ L)
    (ht' : 1 ≤ 2*s*L*t) (hm : 65536*L*s^12 ≤ m) :
    ((a+d)*a)^3*t^2 + (d*a)^3*t - (a^3*t)^2 ≤
      (a^3*t)^2 * (1/(4*s) + m/(8*s)*d^3) := by
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by
    by_contra! hz
    rw [le_antisymm hz ht,mul_zero] at ht'
    norm_num at ht'
  have ha0 : 0 < a := ha ▸ by positivity
  have ha1 : a ≤ 1 := by rw [ha,div_le_iff₀ hs0]; linarith
  have h₁ : (a+d)^3 - a^3 ≤ 7*d := by
    have u : a*d ≤ 1 := by nlinarith
    have v : a^2 ≤ 1 := by nlinarith
    have w : d^2 ≤ 1 := by nlinarith
    have h := mul_le_mul_of_nonneg_right (show 3*a^2+3*a*d+d^2 ≤ 7 by linarith) hd.le
    linarith
  have h₂ : d ≤ 1/(32*s^4) + (32*s^4)^2*d^3 := by
    by_cases h : d ≤ 1/(32*s^4)
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have hh := (div_lt_iff₀ (by positivity : 0 < 32*s^4)).mp (not_le.mp h)
    have hq : 1 ≤ (d*(32*s^4))^2 := by nlinarith
    apply le_add_of_nonneg_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hq hd.le]
  have h₃ : 7*s^3*d + s^3/t*d^3 ≤ 1/(4*s)+m/(8*s)*d^3 := by
    have ht'' : s^3/t ≤ 2*L*s^4 := by
      rw [div_le_iff₀ ht0]
      nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ s^3 by positivity)]
    have hconst : 7*s^3*(1/(32*s^4)) ≤ 1/(4*s) := by
      field_simp; norm_num
    have hhigh : 7*s^3*(32*s^4)^2 + 2*L*s^4 ≤ m/(8*s) := by
      rw [le_div_iff₀ (by positivity)]
      have ha : s^5 ≤ s^12 := pow_le_pow_right₀ hs (by decide)
      have hb := mul_le_mul_of_nonneg_left ha hL0.le
      have hc := mul_le_mul_of_nonneg_right hL (show 0 ≤ s^12 by positivity)
      linarith only [hm,hb,hc,show 0 ≤ s^12 by positivity]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 7*s^3 by positivity), hconst,
      mul_le_mul_of_nonneg_right hhigh (show 0 ≤ d^3 by positivity),
      mul_le_mul_of_nonneg_right ht'' (show 0 ≤ d^3 by positivity)]
  have h₄ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ a^3*t^2 by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (sq_nonneg (a^3*t)))
  calc
    _ ≤ 7*d*(a^3*t^2)+(d*a)^3*t := by linarith only [h₄]
    _ = _ := by rw [ha]; field_simp

def mu (s : ℕ) (W : Finset (ZMod p)) := (1/(s:ℝ))^3 * dens W

theorem covariance {s L x y m : ℕ} (hs : 0 < s) (hL : 0 < L)
    (W : Finset (ZMod p)) (hW : p ≤ 2*(s*L)*W.card)
    (hx : 0 < x) (hy : 0 < y) (h₁ : s*x ∣ P) (h₂ : s*y ∣ P)
    (hp : P*P < p) (hm : 65536*L*s^12 ≤ m) :
    (𝔼 z : Three P × Coeff p, (seen s W z x - mu s W) * (seen s W z y - mu s W)) ≤
      mu s W ^ 2 * (1/(4*(s:ℝ)) + (m:ℝ)/(8*s)*(1/(den x y:ℝ))^3) := by
  simp only [sub_mul,mul_sub,expect_sub_distrib,← expect_mul, ← mul_expect,
    Fintype.expect_const,seen_avg W hs h₁ hx hp, seen_avg W hs h₂ hy hp,mu]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : 1 ≤ 2*(s:ℝ)*(L:ℝ)*dens W := by
    unfold dens
    rw [← mul_div_assoc,le_div_iff₀ hp',one_mul,mul_assoc 2 (s:ℝ)]
    exact_mod_cast hW
  have hd : 1 ≤ (den x y:ℝ) := by exact_mod_cast den_pos (x:=x) hy
  have hn := normalize (s:=s) (a:=1/(s:ℝ)) (d:=1/(den x y:ℝ)) (L:=L) (m:=m)
    (by exact_mod_cast hs) rfl (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith))
    (dens_nn W) (by exact_mod_cast hL) ht (by exact_mod_cast hm)
  linarith only [hn,seen_second W hs hx hy h₁ h₂ hp]

end
end Astra963.Grid

