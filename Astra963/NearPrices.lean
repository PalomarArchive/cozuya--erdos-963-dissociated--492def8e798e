module

public import Astra963.NearBudget
public import Mathlib.Tactic.IntervalCases

/-! Prices on a finite mesh. Each price is the first mesh point with
enough candidates, or one if no such point exists. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

def flag (k n : ℕ) : ℝ := if n < k then 1 else 0

def price {α : Type} (F : ℝ → Finset α) (J k : ℕ) :=
  grid J (fun h => flag k (F h).card)

variable {α : Type} {F : ℝ → Finset α} {J k i j : ℕ}

lemma flag_nn (k n) : 0 ≤ flag k n := by unfold flag; split <;> norm_num

lemma price_nn (F : ℝ → Finset α) (J k) : 0 ≤ price F J k :=
  div_nonneg (sum_nonneg fun _ _ => flag_nn ..) (by positivity)

lemma price_mono (F : ℝ → Finset α) (J : ℕ) : Monotone (price F J) := by
  intro i j hij
  apply grid_mono
  intro x _ _
  unfold flag
  split_ifs <;> first | norm_num; done | omega

lemma price_enough (hF : Monotone F) (hj : 0 < J) (hp : price F J k < 1) :
    k ≤ (F (price F J k)).card := by
  let A := (range J).filter (fun i => (F (node J i)).card < k)
  have he : price F J k = node J A.card := by
    rw [price,grid_eq,node]
    simp only [A,flag,sum_boole]
  rw [he] at hp ⊢
  have ha : A.card < J := by
    rw [node,div_lt_one (by positivity)] at hp
    exact_mod_cast hp
  by_contra! hn
  have hs : range (A.card+1) ⊆ A := by
    intro i hi
    have hh : i ≤ A.card := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr (hh.trans_lt ha),
      lt_of_le_of_lt (card_le_card (hF (by unfold node; gcongr))) hn⟩
  have := card_le_card hs
  rw [card_range] at this
  omega

lemma fee_early (S H J a) : fee .early S H J a = price (pool .early S H a) J 1 := by
  unfold fee price
  congr 1
  funext x
  by_cases h : (pool .early S H a x).card = 0 <;> simp [pay,flag,count,h]

lemma w_anti : Antitone w := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases h : 5 ≤ n
  · rw [w_zero h,w_zero (show 5 ≤ n+1 by omega)]
  interval_cases n <;> norm_num [w]

lemma w_formula (n : ℕ) :
    w n = 4/7 * (flag 1 n + flag 2 n + flag 5 n) +
      3/7 * (flag 1 n + flag 3 n + flag 4 n) := by
  by_cases h : 5 ≤ n
  · rw [w_zero h]
    simp [flag,show ¬ n<1 by omega,show ¬ n<2 by omega,show ¬ n<3 by omega,
      show ¬ n<4 by omega,show ¬ n<5 by omega]
  interval_cases n <;> norm_num [w,flag]

lemma grid_add (J : ℕ) (f g : ℝ → ℝ) :
    grid J (fun x => f x + g x) = grid J f + grid J g := map_add _ f g

lemma grid_mul (J : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    grid J (fun x => c*f x) = c*grid J f := map_smul _ c f

lemma trim_grid (hF : Monotone F) (hj : 0 < J)
    (hc : grid J (fun h => trim h (F h).card) < 1) :
    grid J (fun h => trim h (F h).card) = grid J (fun h => w (F h).card) := by
  let g := fun i => w (F (node J i)).card
  let bad := (range J).filter (fun i => ¬ node J i * g i < 1)
  by_cases hb : bad.Nonempty
  · let i := bad.min' hb
    have hi : i ∈ bad := min'_mem _ hb
    have hiJ := mem_range.mp (mem_filter.mp hi).1
    have hi' : 1 ≤ node J i * g i := le_of_not_gt (mem_filter.mp hi).2
    have ha (j) (hj' : j ∈ range i) : g i ≤ trim (node J j) (F (node J j)).card := by
      have hji := mem_range.mp hj'
      have hn : j ∉ bad := fun h => hji.not_ge (min'_le bad j h)
      have ht : node J j * g j < 1 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨mem_range.mpr (hji.trans hiJ),h⟩)
      rw [trim,ite_eq_left ht]
      exact w_anti (card_le_card (hF (by unfold node; gcongr)))
    have hl := sum_le_sum ha
    rw [sum_const,card_range,nsmul_eq_mul] at hl
    have hs : range i ⊆ range J := range_mono hiJ.le
    have ht := hl.trans (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
      (pay_bounds Kind.last (node J j) (F (node J j)).card).1))
    exfalso
    apply hc.not_ge
    rw [grid_eq]
    apply hi'.trans
    unfold node
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ht (by positivity)
  rw [grid_eq,grid_eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  unfold trim
  exact ite_eq_left (by by_contra h; exact hb ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)

theorem terminal_prices (hF : Monotone F) (hj : 0 < J)
    (hc : grid J (fun h => trim h (F h).card) < 1) :
    price F J 1 + price F J 2 + price F J 5 ≤ grid J (fun h => trim h (F h).card) ∨
    price F J 1 + price F J 3 + price F J 4 ≤ grid J (fun h => trim h (F h).card) := by
  rw [trim_grid hF hj hc]
  simp_rw [w_formula,grid_add,grid_mul,grid_add]
  unfold price
  by_cases h : grid J (fun x => flag 1 (F x).card) + grid J (fun x => flag 2 (F x).card) +
      grid J (fun x => flag 5 (F x).card) ≤
      grid J (fun x => flag 1 (F x).card) + grid J (fun x => flag 3 (F x).card) +
      grid J (fun x => flag 4 (F x).card)
  · left; linarith only [h]
  right; linarith only [h]

end Astra963.Near
