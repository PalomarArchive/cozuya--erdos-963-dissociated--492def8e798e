module

public import Astra963.NearMean
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Half-open rounding windows. A phase shift preserving the second factor
removes the fractional parts from a floor difference exactly. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

def box (r z : ℝ) : Finset ℤ := Ioc ⌊z-r⌋ ⌊z+r⌋
def W (r z : ℝ) : ℝ := (⌊z+r⌋ : ℝ) - ⌊z-r⌋

variable {r s z : ℝ} {j : ℤ}

lemma mem_box : j ∈ box r z ↔ z-r < (j:ℝ) ∧ (j:ℝ) ≤ z+r := by
  rw [box, mem_Ioc, Int.floor_lt,Int.le_floor]

lemma box_err (h : j ∈ box r z) : |z - j| ≤ r := by
  rw [mem_box] at h
  exact abs_le.mpr (by constructor <;> linarith)

lemma box_mono (h : r ≤ s) : box r z ⊆ box s z := by
  intro i hi
  rw [mem_box] at hi ⊢
  constructor <;> linarith

lemma box_card (hr : 0 ≤ r) (z : ℝ) : ((box r z).card : ℝ) = W r z := by
  have hh : ⌊z-r⌋ ≤ ⌊z+r⌋ := Int.floor_mono (by linarith)
  rw [box,Int.card_Ioc, ← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hh),
    Int.cast_sub,W]

lemma W_nn (hr : 0 ≤ r) (z : ℝ) : 0 ≤ W r z := by
  rw [← box_card hr]
  positivity

lemma W_le {k : ℕ} (hk : 2*r ≤ (k:ℝ)) (z : ℝ) : W r z ≤ k := by
  have h : ⌊z+r⌋ ≤ ⌊z-r+(k:ℝ)⌋ := Int.floor_mono (by linarith)
  rw [Int.floor_add_natCast] at h
  rw [W,sub_le_iff_le_add', ← Int.cast_natCast (R:=ℝ) k, ← Int.cast_add]
  exact_mod_cast h

lemma W_one (hr : 2*r ≤ 1) (z : ℝ) : W r z ≤ 1 := by
  simpa using W_le (k:=1) (by simpa using hr : 2*r ≤ (↑(1:ℕ):ℝ)) z

lemma W_two (hr : r ≤ 1) (z : ℝ) : W r z ≤ 2 := by
  simpa using W_le (k:=2) (r:=r) (by push_cast; linarith) z

lemma W_shift (r z : ℝ) (j : ℤ) : W r (z+j) = W r z := by
  unfold W
  rw [add_right_comm,add_sub_right_comm,Int.floor_add_intCast,Int.floor_add_intCast]
  push_cast
  ring

lemma Bd.W {α : Type} (hr : 0 ≤ r) (f : α → ℝ) : Bd (fun x => Near.W r (f x)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*r)
  exact Bd.of_bounds (fun _ => W_nn hr _) (fun _ => W_le hk.le _)

variable {G : Type} [AddCommGroup G]

lemma av_window {f g : G → ℝ} {t : G} (r : ℝ) (hg : Bd g)
    (hf : ∀ x, ∃ j : ℤ, f (x+t) = f x + 2*r + j) (hs : ∀ x, g (x+t) = g x) :
    av (fun x => W r (f x) * g x) = 2*r * av g := by
  let F := fun x => Int.fract (f x-r) * g x
  have hF : Bd F := (Bd.of_bounds (b:=1) (fun _ => Int.fract_nonneg _) (fun _ =>
    (Int.fract_lt_one _).le)).mul hg
  have he : ∀ x, W r (f x) * g x = 2*r*g x + F x - F (x+t) := by
    intro x
    obtain ⟨j,h⟩ := hf x
    unfold F
    rw [hs,h, show f x + 2*r + (j:ℝ) - r = f x + r + j by ring,Int.fract_add_intCast]
    unfold Int.fract W
    ring
  simp_rw [he]
  rw [av_sub,av_add,av_mul,av_shift hF]
  ring

lemma av_W {f : G → ℝ} {t : G} (r : ℝ) (hf : ∀ x, f (x+t) = f x + 2*r) :
    av (fun x => W r (f x)) = 2*r := by
  simpa using av_window (f:=f) (t:=t) r (Bd.const 1)
    (fun x => ⟨0, by simp [hf]⟩) (fun _ => rfl)

lemma av_W_mul_le {f g : G → ℝ} {b : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hg : Bd g) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ k : ℤ, ∃ t : G, (∀ x, ∃ j : ℤ, f (x+t) = f x + k/b + j) ∧
      (∀ x, g (x+t) = g x)) :
    av (fun x => W r (f x) * g x) ≤ (2*r+1/b) * av g := by
  let k := ⌈2*r*b⌉
  let s := (k:ℝ)/b/2
  have h₁ : r ≤ s := by
    unfold s
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ hb]
    linarith [Int.le_ceil (2*r*b)]
  have h₂ : 2*s ≤ 2*r+1/b := by
    have hk : (k:ℝ) ≤ 2*r*b+1 := (Int.ceil_lt_add_one _).le
    unfold s
    field_simp
    linarith
  obtain ⟨t,ht,hs⟩ := h k
  have he := av_window (f:=f) (t:=t) s hg (fun x => by
    rw [show 2*s = k/b by unfold s; ring]
    exact ht x) hs
  refine (av_mono ((Bd.W hr f).mul hg) ((Bd.W (hr.trans h₁) f).mul hg) ?_).trans
    (he.le.trans (mul_le_mul_of_nonneg_right h₂ (le_av hg hn)))
  intro x
  apply mul_le_mul_of_nonneg_right _ (hn x)
  rw [← box_card hr,← box_card (hr.trans h₁)]
  exact_mod_cast card_le_card (box_mono (z:=f x) h₁)

end Astra963.Near
