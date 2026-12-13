module

public import Astra963.Real
public import Astra963.Upper

/-!
Putting together the lower bound for arbitrary sets and the upper
bound from the integer interval. The leading equivalence is included
for comparison. The new information here is in the second term.
-/

@[expose] public section

open Filter Asymptotics
namespace Astra963

theorem f_lower {n : ℕ} (h : 2^164 ≤ Nat.log 2 n) :
    Nat.log 2 n + gain n ≤ f n := by
  apply le_f
  intro S hs
  subst n
  obtain ⟨T,ht,hc,hd⟩ := erdos963_rate S h
  exact ⟨T,ht,hc.ge,hd⟩

theorem log_int_bounds (n : ℕ) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 n ∧ Real.logb 2 n < (Nat.log 2 n : ℝ) + 1 := by
  constructor
  · simpa using Real.natLog_le_logb n 2
  · have h := Nat.lt_floor_add_one (Real.logb (2:ℕ) n)
    rw [Real.natFloor_logb_natCast] at h
    simpa using h

theorem erdos963_difference :
    Tendsto (fun n : ℕ => (f n : ℝ) - Real.logb 2 n) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨m,hm⟩ := exists_nat_gt (b+1)
  filter_upwards [erdos963_plus m] with n hn
  have hb : Nat.log 2 n + m ≤ f n := by
    refine le_f ?_
    intro S hs
    obtain ⟨T,ht,hc,hd⟩ := hn S hs
    exact ⟨T,ht,hc.ge,hd⟩
  have hb' : (Nat.log 2 n:ℝ) + m ≤ (f n:ℝ) := by exact_mod_cast hb
  linarith only [hm, hb', (log_int_bounds n).2]

theorem f_bounds {n : ℕ} (h : 2^164 ≤ Nat.log 2 n) :
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    L + J/3 - 4 * Real.logb 2 J - 60 ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ L + J/2 + 4 := by
  let l := Nat.log 2 n
  let j := Nat.log 2 l
  let L := Real.logb 2 n
  let J := Real.logb 2 L
  have hl : (l:ℝ) ≤ L ∧ L < (l:ℝ) + 1 := log_int_bounds n
  have hj : (j:ℝ) ≤ Real.logb 2 l ∧ Real.logb 2 l < (j:ℝ) + 1 := log_int_bounds l
  have h₁ : 2 ≤ l := le_trans (by decide : 2 ≤ 2^164) h
  have h₂ : 0 < j := Nat.log_pos (by decide) h₁
  have hl' : 2 ≤ (l:ℝ) := by exact_mod_cast h₁
  have hj' : (j:ℝ) ≤ J :=
    hj.1.trans (Real.logb_le_logb_of_le (by norm_num) (by linarith) hl.1)
  have hj'' : J ≤ (j:ℝ) + 2 := by
    have hm : L ≤ 2 * (l:ℝ) := by linarith
    have hJ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by linarith : 0 < L) hm
    have he : Real.logb 2 2 = 1 := by
      exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    rw [Real.logb_mul (by norm_num) (by linarith), he] at hJ
    unfold J
    linarith
  have hn : 2 ≤ n := by
    by_contra! hn
    interval_cases n <;> norm_num at h
  constructor
  · have h₃ : (Nat.log 2 j:ℝ) ≤ Real.logb 2 J :=
      (log_int_bounds j).1.trans (Real.logb_le_logb_of_le (by norm_num)
        (by positivity) hj')
    have hg : 3 * l + j ≤ 3 * f n + 3*(56+4*Nat.log 2 j) + 2 := by
      have hf : l + (j/3 - (56 + 4*Nat.log 2 j)) ≤ f n := f_lower h
      omega
    have hg' : 3 * (l:ℝ) + j ≤ 3 * (f n:ℝ) + 3*(56+4*(Nat.log 2 j:ℝ)) + 2 := by
      exact_mod_cast hg
    change L + J/3 - 4 * Real.logb 2 J - 60 ≤ _
    linarith only [hl.2,hj'',h₃,hg']
  · have hu : 2 * (f n:ℝ) ≤ 2 * (l:ℝ) + j + 8 := by
      exact_mod_cast (show 2*f n ≤ 2*l+j+8 from f_upper hn)
    change _ ≤ L + J/2 + 4
    linarith only [hl.1,hj',hu]


private theorem bounds_eventually (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, i ≤ Nat.log 2 n := by
  filter_upwards [eventually_ge_atTop (2^i : ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

private theorem log_to_inf :
    Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private theorem small_log (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 0 < x ∧ 4 * Real.logb 2 x + 60 ≤ c*x := by
  filter_upwards [eventually_ge_atTop (120 / c), eventually_gt_atTop (0:ℝ),
    (Real.isLittleO_logb_id_atTop (b := 2)).bound (show 0 < c/8 by positivity)]
    with x hx hx' h
  have h₁ := (div_le_iff₀ hc).mp hx
  simp only [Real.norm_eq_abs, id, abs_of_pos hx'] at h
  exact ⟨hx',by linarith [le_abs_self (Real.logb 2 x)]⟩

/-- For every tolerance the second term lies eventually between
(1/3 - ε) and (1/2 + ε) times the second logarithm. -/
theorem erdos963_second (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let L := Real.logb 2 n
                        let J := Real.logb 2 L
                        L + (1/3-ε)*J ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ L + (1/2+ε)*J := by
  have hj : Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 n)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp log_to_inf
  filter_upwards [bounds_eventually (2^164), hj.eventually (small_log ε hε),
    hj.eventually (eventually_ge_atTop (4/ε))] with n hn h h'
  have h₁ := (f_bounds hn).1
  have h₂ := (f_bounds hn).2
  have h₃ := (div_le_iff₀ hε).mp h'
  constructor <;> linarith [h.2]

/-- The leading asymptotic equivalence in the usual formalization of Erdős 963. -/
theorem erdos963_asymptotic :
    (fun n : ℕ => (f n:ℝ)) ~[atTop] (fun n : ℕ => Real.logb 2 n) := by
  apply Asymptotics.IsLittleO.isEquivalent
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [bounds_eventually (2^164), log_to_inf.eventually (small_log c hc),
    erdos963_difference.eventually (eventually_ge_atTop 0)] with n hn h h'
  have hu := (f_bounds hn).2
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg h',abs_of_pos h.1]
  linarith only [hu,h.2,mul_pos hc h.1]

end Astra963

#print axioms Astra963.f_bounds
#print axioms Astra963.erdos963_difference
#print axioms Astra963.erdos963_second
#print axioms Astra963.erdos963_asymptotic

