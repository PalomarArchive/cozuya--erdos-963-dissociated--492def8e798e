module

public import Astra963.NearCells

/-! Reduction to a set of exactly 8·2^d positive integers in which fewer than
half the elements are divisible by p for each p ≥ 2. -/

@[expose] public section

namespace Astra963.Near
open Finset

def Select (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ a : Fin k → ℕ, (∀ i, a i ∈ S) ∧ Free (fun i => (a i : ℤ))

def Rare (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, 2 ≤ p → 2 * (S.filter (p ∣ ·)).card < S.card

variable {S : Finset ℕ} {d : ℕ}

lemma Select.mono {T : Finset ℕ} (h : Select T d) (hs : T ⊆ S) : Select S d := by
  obtain ⟨a,ha,hf⟩ := h
  exact ⟨a,fun i => hs (ha i),hf⟩

lemma Select.scale {p : ℕ} (hp : 0 < p) (hs : ∀ x ∈ S, p ∣ x)
    (h : Select (S.image (· / p)) d) : Select S d := by
  obtain ⟨a,ha,hf⟩ := h
  refine ⟨fun i => p*a i,?_,?_⟩
  · intro i
    obtain ⟨x,hx,he⟩ := mem_image.mp (ha i)
    change p*a i ∈ S
    rwa [← he,Nat.mul_div_cancel' (hs _ hx)]
  intro e he hr
  apply hf e he
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
  rw [mul_zero, mul_sum]
  convert hr using 1
  apply sum_congr rfl
  intro i _
  push_cast
  ring

lemma Select.adjoin {p : ℕ} (h : Select (S.filter (p ∣ ·)) d)
    {x : ℕ} (hx : x ∈ S) (hp : ¬ p ∣ x) : Select S (d+1) := by
  obtain ⟨a,ha,hf⟩ := h
  refine ⟨Fin.cons x a,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact (mem_filter.mp (ha i)).1
  intro e he hr
  rw [Fin.sum_univ_succ] at hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  have hd : (p:ℤ) ∣ e 0 * x := by
    rw [eq_neg_of_add_eq_zero_left hr, dvd_neg]
    exact dvd_sum (fun i _ => dvd_mul_of_dvd_right
      (by exact_mod_cast (mem_filter.mp (ha i)).2) _)
  have h0 : e 0 = 0 := by
    have hn : ¬ (p:ℤ) ∣ x := by exact_mod_cast hp
    rcases digit (he 0) with h|h|h <;> simp [h,hn] at hd ⊢
  rw [h0, zero_mul, zero_add] at hr
  have hh := hf (fun i => e i.succ) (fun _ => he _) hr
  funext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrFun hh i

lemma Free.abs {a : Fin d → ℤ} (hf : Free a) : Free (fun i => |a i|) := by
  intro e he hr
  let f := fun i => if a i < 0 then -e i else e i
  have h : f = 0 := by
    apply hf
    · intro i
      dsimp [f]
      split <;> simpa using he i
    convert hr using 1
    apply sum_congr rfl
    intro i _
    dsimp [f]
    split
    next hi => rw [abs_of_neg hi, neg_mul, mul_neg]
    next hi => rw [abs_of_nonneg (not_lt.mp hi)]
  funext i
  have hh : f i = 0 := congrFun h i
  dsimp [f] at hh
  split at hh <;> simpa using hh

private def orient (x : ℕ) : ℤ := if x%4=1 then (x:ℤ) else -(x:ℤ)

private lemma orient_abs (x : ℕ) : |orient x| = (x:ℤ) := by
  unfold orient
  split <;> simp

theorem select_small (hs : S.card = 8*2^d) (hr : Rare S)
    (hl : 1 ≤ d) (hd : d ≤ 41) : Select S (d+1) := by
  let T := S.filter (fun x => ¬2 ∣ x)
  have hT : 8*2^(d-1) < T.card := by
    have h₁ := hr 2 (by norm_num)
    have h₂ : (S.filter (2 ∣ ·)).card + T.card = S.card := card_filter_add_card_filter_not _
    rw [show d=d-1+1 by omega,pow_succ] at hs
    omega
  have hu : (T.image orient).card = T.card := by
    apply card_image_of_injective
    intro x y h
    have := congrArg abs h
    simpa only [orient_abs,Nat.cast_inj] using this
  have hsel : Has (T.image orient) (d+1) := by
    by_contra hn
    have hc := signed_odd_bound hn hd hl (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have := (mem_filter.mp hx).2
      unfold orient
      split <;> omega)
    omega
  obtain ⟨a,ha,hf⟩ := hsel
  refine ⟨fun i => (a i).natAbs,?_,?_⟩
  · intro i
    obtain ⟨x,hx,he⟩ := mem_image.mp (ha i)
    have hh := orient_abs x
    rw [he] at hh
    rw [← Int.natCast_natAbs] at hh
    have : (a i).natAbs=x := by exact_mod_cast hh
    change (a i).natAbs ∈ S
    rw [this]
    exact (mem_filter.mp hx).1
  simpa only [Int.natCast_natAbs] using hf.abs

def LargeCase : Prop :=
  ∀ (d : ℕ), 42 ≤ d → ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) →
    S.card = 8*2^d → Rare S → Select S (d+1)


/-- Descent by division, with a secondary induction on the largest entry. -/
theorem select_all (large : LargeCase) (d : ℕ) (S : Finset ℕ)
    (hp : ∀ x ∈ S, 0 < x) (hs : 8*2^d ≤ S.card) : Select S (d+1) := by
  induction d generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) hs)
    refine ⟨fun _ => x,fun _ => hx,?_⟩
    intro e he hr
    simp [(hp x hx).ne'] at hr
    funext i
    fin_cases i
    exact hr
  | succ d ih =>
    obtain ⟨T,hts,ht⟩ := exists_subset_card_eq hs
    apply Select.mono _ hts
    have hp' : ∀ x ∈ T, 0 < x := fun x hx => hp _ (hts hx)
    have hb : ∀ x ∈ T, x ≤ T.sup id := fun x hx => le_sup (f:=id) hx
    generalize T.sup id = B at hb
    clear hts hs hp S
    induction B generalizing T with
    | zero =>
      obtain ⟨x,hx⟩ := card_pos.mp (by rw [ht]; positivity)
      exact ((hp' _ hx).not_ge (hb _ hx)).elim
    | succ B idiv =>
      by_cases hr : Rare T
      · by_cases h : 42 ≤ d+1
        · exact large _ h T hp' ht hr
        exact select_small ht hr (by omega) (by omega)
      unfold Rare at hr
      push Not at hr
      obtain ⟨p,hp,hc⟩ := hr
      by_cases ha : ∀ x ∈ T, p ∣ x
      · apply Select.scale (by omega : 0 < p) ha
        apply idiv
        · rw [card_image_of_injOn,ht]
          intro x hx y hy he
          change x/p=y/p at he
          simpa [Nat.mul_div_cancel' (ha x hx),Nat.mul_div_cancel' (ha y hy)]
            using congrArg (p * ·) he
        · intro y hy
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          have h := Nat.mul_div_cancel' (ha x hx)
          have hx' := hp' x hx
          by_contra! hz
          rw [Nat.eq_zero_of_le_zero hz,mul_zero] at h
          omega
        · intro y hy
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          have := Nat.div_lt_self (hp' _ hx) hp
          have := hb x hx
          omega
      push Not at ha
      obtain ⟨x,hx,he⟩ := ha
      exact (ih (T.filter (p ∣ ·)) (fun y hy => hp' _ (mem_filter.mp hy).1)
        (by rw [pow_succ] at ht; omega)).adjoin hx he

end Astra963.Near
