module

public import Astra963.NearTail

/-! Some finite mesh and some phase choice have total cost below one. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

def expense (S : Finset ℕ) (d : ℕ) (h : ℝ) :=
  (∑ i ∈ range d, cost .early S (2^i) h) + cost .last S (2^d) h

def fee (o : Kind) (S : Finset ℕ) (H J : ℕ) (a : State) :=
  grid J (fun h => pay o h (count o S H h a))

lemma lin_sum {ι α : Type} (M : (α → ℝ) →ₗ[ℝ] ℝ) (s : Finset ι) (F : α → ι → ℝ) :
    M (fun a => ∑ i ∈ s, F a i) = ∑ i ∈ s, M (fun a => F a i) := by
  rw [← map_sum]
  congr 1
  funext x
  rw [Finset.sum_apply]

lemma expense_total {j : ℕ} {S : Finset ℕ} (hs : Setup j S) :
    area (expense S (40+j)) < 1 := by
  unfold expense
  rw [show (fun h => (∑ i ∈ range (40+j), cost .early S (2^i) h) + cost .last S (2^(40+j)) h) =
      (fun h => ∑ i ∈ range (40+j), cost .early S (2^i) h) + cost .last S (2^(40+j)) from rfl,
    map_add,lin_sum]
  simp only [area_cost _ S j, sum_add_distrib,factor,one_mul,sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith only [early_total hs,last_total hs,err_total j]

lemma mean_fee (o S H J) : mean (fee o S H J) = grid J (cost o S H) := by
  unfold fee
  simp only [grid_eq,div_eq_mul_inv,mean_mul',mean_sum,cost]

lemma Bd.fee (o S H J) : Bd (Near.fee o S H J) := by
  unfold Near.fee
  simp only [grid_eq,div_eq_mul_inv]
  exact (Bd.sum (F:=fun i a => Near.pay o (node J i) (count o S H (node J i) a))
    (fun i _ => Bd.pay ..)).mul (Bd.const _)

lemma fee_nn (o S H J a) : 0 ≤ fee o S H J a :=
  div_nonneg (sum_nonneg fun _ _ => (pay_bounds ..).1) (Nat.cast_nonneg _)

theorem budget {j : ℕ} {S : Finset ℕ} (hs : Setup j S) :
    ∃ J : ℕ, 0 < J ∧ ∃ a : State, (∑ i ∈ range (40+j), fee .early S (2^i) J a) +
      fee .last S (2^(40+j)) J a < 1 := by
  let d := 40+j
  have hb : Bd (expense S d) :=
    (Bd.sum (F:=fun i => cost .early S (2^i)) (fun _ _ => Bd.cost ..)).add (Bd.cost ..)
  obtain ⟨J,hj,h⟩ := grid_exists hb (expense_total hs)
  refine ⟨J,hj,?_⟩
  by_contra! h'
  have hl := le_mean ((Bd.sum (s:=range d) (F:=fun i => fee .early S (2^i) J)
    (fun _ _ => Bd.fee ..)).add (Bd.fee .last S (2^d) J)) h'
  rw [mean_add,mean_sum] at hl
  simp only [mean_fee] at hl
  apply h.not_ge
  change 1 ≤ grid J ((fun h => ∑ i ∈ range d, cost .early S (2^i) h) + cost .last S (2^d))
  rw [map_add, lin_sum]
  exact hl

end Astra963.Near
