module

public import Astra963.NearError

/-! The actual finite candidate sets and the cost functions. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

structure Setup (j : ℕ) (S : Finset ℕ) : Prop where
  pos : ∀ x ∈ S, 0 < x
  size : S.card = 8*2^(42+j)
  rare : Rare S

abbrev Point := (_ : ℕ) × (_ : ℤ) × ℤ

def width (o : Kind) (H : ℕ) : ℝ := H * (o.step:ℝ)

def pool (o : Kind) (S : Finset ℕ) (H : ℕ) (a : State) (h : ℝ) : Finset Point :=
  S.sigma fun x => (box h (x*a.1)).sigma fun q =>
    hits o S x q (rad o S (width o H) h) (phase (width o H) x q a.2)

def count (o : Kind) (S : Finset ℕ) (H : ℕ) (h : ℝ) (a : State) :=
  (pool o S H a h).card

variable {o : Kind} {j H : ℕ} {S : Finset ℕ} {a : State} {h : ℝ}

theorem Setup.card_pos (hs : Setup j S) : 0 < S.card := by rw [hs.size]; positivity

theorem Setup.size_real (hs : Setup j S) : (S.card:ℝ) = 8*2^(42+j) := by exact_mod_cast hs.size

lemma width_pos (o : Kind) (hH : 0 < H) : 0 < width o H :=
  mul_pos (by positivity) (by exact_mod_cast o.step_pos)

lemma pool_mono (hs : Setup j S) (o) (hH : 0 < H) (a : State) :
    Monotone (pool o S H a) := by
  intro u v huv
  apply sigma_mono (Subset.refl _) (fun x => sigma_mono (box_mono huv) ?_)
  intro q
  apply filter_subset_filter
  apply filter_subset_filter
  exact box_mono (mul_le_mul_of_nonneg_left
    (rad_mono o hs.card_pos hs.rare (width_pos o hH) huv) (by positivity))

lemma mem_pool {p : Point} (hp : p ∈ pool o S H a h) (hs : Setup j S) (hH : 0 < H)
    (hh : 0 ≤ h) :
    p.1 ∈ S ∧ o.ok p.2.2 ∧ |(p.1:ℝ)*a.1-p.2.1| ≤ h ∧
    |(p.1:ℝ)*a.2.1 + p.2.1*a.2.2 - H*(p.2.2:ℝ)| ≤ h := by
  obtain ⟨hx,hp⟩ := mem_sigma.mp hp
  obtain ⟨hq,hk⟩ := mem_sigma.mp hp
  obtain ⟨hk,ho⟩ := mem_filter.mp (mem_filter.mp hk).1
  refine ⟨hx,ho,box_err hq,?_⟩
  have hw := width_pos o hH
  have hb := box_err hk
  have h₁ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) H)
  rw [← mul_assoc] at h₁
  apply le_trans _ ((h₁).trans (rad_le o hs.card_pos hs.rare hw hh))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H), ← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
  apply le_of_eq
  congr 1
  rw [mul_sub,← mul_assoc,← width,phase,mul_div_cancel₀ _ hw.ne']

theorem count_cast (o S H h) :
    (fun a => (count o S H h a:ℝ)) = Z o S (width o H) (rad o S (width o H) h) h := by
  funext a
  simp only [count,pool,card_sigma,Nat.cast_sum,Z,row,B,hit]

theorem count_moments (hs : Setup j S) (hL : 2 ≤ width o H) (hh : 0 < h) (hh' : h ≤ 1) :
    Moments (fun a => (count o S H h a:ℝ)) (target o S.card (width o H)*h^2) (eta j/h) := by
  rw [count_cast]
  let R := √(S.card:ℝ)
  have hR : 0 < R := Real.sqrt_pos.mpr (by exact_mod_cast hs.card_pos)
  have he : (S.card:ℝ) = R^2 := (Real.sq_sqrt (by positivity)).symm
  have hm := moments_Z o hs.pos hs.card_pos hs.rare hL hh hh' hR he
  have hl := eta_bound j hR (hs.size_real.symm.trans he)
  refine ⟨hm.bound,hm.avg,hm.second.trans ?_⟩
  gcongr

def w : ℕ → ℝ
  | 0 => 3
  | 1 => 2
  | 2 => 10/7
  | 3 => 1
  | 4 => 4/7
  | _ => 0

def trim (h : ℝ) (z : ℕ) : ℝ := if h*w z < 1 then w z else 0

def pay : Kind → ℝ → ℕ → ℝ
  | .early, _, z => if z=0 then 1 else 0
  | .last, h, z => trim h z

def factor : Kind → ℝ | .early => 1 | .last => 4

lemma w_zero {z : ℕ} (hz : 5 ≤ z) : w z = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hz
  rw [add_comm]
  rfl

lemma w_bounds (z : ℕ) : 0 ≤ w z ∧ w z ≤ 3 := by
  by_cases h : 5 ≤ z
  · rw [w_zero h]; norm_num
  interval_cases z <;> norm_num [w]

lemma factor_bound (o : Kind) : 1 ≤ factor o ∧ factor o ≤ 4 := by cases o <;> norm_num [factor]

lemma pay_bounds (o h z) : 0 ≤ pay o h z ∧ pay o h z ≤ factor o := by
  cases o with
  | early => simp only [pay,factor]; split <;> norm_num
  | last =>
    have := w_bounds z
    simp only [pay,trim,factor]
    split <;> constructor <;> linarith

lemma Bd.pay (o h) (f : State → ℕ) : Bd (fun a => Near.pay o h (f a)) :=
  Bd.of_bounds (fun _ => (pay_bounds ..).1) (fun _ => (pay_bounds ..).2)

def cost (o : Kind) (S : Finset ℕ) (H : ℕ) (h : ℝ) :=
  mean (fun a => pay o h (count o S H h a))

lemma cost_le (o S H h) : cost o S H h ≤ factor o :=
  mean_le (Bd.pay o h _) fun _ => (pay_bounds ..).2

lemma Bd.cost (o S H) : Bd (Near.cost o S H) :=
  Bd.of_bounds (fun h => le_mean (Bd.pay o h _) (fun _ => (pay_bounds ..).1))
    (fun h => cost_le o S H h)

def mainCost (o : Kind) (S : Finset ℕ) (j H : ℕ) (h : ℝ) :=
  cost o S H h - factor o * err j h

lemma Bd.mainCost (o S j H) : Bd (Near.mainCost o S j H) :=
  (Bd.cost o S H).sub ((Bd.const _).mul (Bd.err j))

lemma area_cost (o S j H) :
    area (cost o S H) = area (mainCost o S j H) + factor o * area (err j) := by
  have h : mainCost o S j H = cost o S H - factor o • err j := rfl
  rw [h,map_sub,map_smul,smul_eq_mul,sub_add_cancel]

end Astra963.Near
