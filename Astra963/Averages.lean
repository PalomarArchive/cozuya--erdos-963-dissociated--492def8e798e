module

public import Astra963.Residues

/-! Real adjacent averages and monotone bounds on prefix sums. -/

@[expose] public section

noncomputable section
namespace Astra963.Sweep
open Finset

def unit : ℕ → ℝ := fun i => (unitZ i : ℝ)

def mix (i : ℕ) (u : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j = i ∨ j = i+1 then (u i + u (i+1))/2 else u j

def run : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [],u => u
  | i::w,u => run w (mix i u)

theorem run_append (w v : List ℕ) (u : ℕ → ℝ) :
    run (w++v) u = run v (run w u) := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih => exact ih _

theorem run_mul (w : List ℕ) (a : ℝ) (u : ℕ → ℝ) :
    run w (fun j => a*u j) = fun j => a*run w u j := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
    have h : mix i (fun j => a*u j) = fun j => a*mix i u j := by
      funext j
      unfold mix
      split <;> ring
    simp only [run,h,ih]

theorem out_eq (w : List ℕ) (u : ℕ → ℤ) :
    (out w u : ℝ) = 2^w.length * run w (fun j => (u j : ℝ)) 0 := by
  induction w generalizing u with
  | nil => simp [out,run]
  | cons i w ih =>
    have h : (fun j => (twice i u j : ℝ)) =
        fun j => 2*mix i (fun k => (u k : ℝ)) j := by
      funext j
      unfold twice mix
      split <;> push_cast <;> ring
    rw [out,ih,h,run_mul,run,List.length_cons,pow_succ]
    ring

theorem run_pos (w : List ℕ) (u : ℕ → ℝ) (hu : 0 < u 0) (hn : ∀ j, 0 ≤ u j) :
    0 < run w u 0 := by
  induction w generalizing u with
  | nil => exact hu
  | cons i w ih =>
    rw [run]
    apply ih
    · unfold mix
      split
      · have : i = 0 := by omega
        rw [this]
        exact half_pos (add_pos_of_pos_of_nonneg hu (hn _))
      · exact hu
    · intro j
      unfold mix
      split
      · exact div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)
      · exact hn _

theorem schedule_modulus {w : List ℕ} (hw : Walk w) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) = 2^w.length * run w unit 0 ∧
      ∃ c : Fin w.length → ℕ, (∀ i, c i < q) ∧ BalancedModular q c := by
  have hp : 0 < run w unit 0 := by
    apply run_pos _ _ (by norm_num [unit,unitZ])
    intro j
    simp only [unit,unitZ]
    split <;> norm_num
  have ho : (out w unitZ : ℝ) = 2^w.length * run w unit 0 := out_eq _ _
  have h : 0 < out w unitZ := by
    have hh : (0 : ℝ) < out w unitZ := ho.symm ▸ mul_pos (by positivity) hp
    exact_mod_cast hh
  refine ⟨(out w unitZ).toNat, by omega, ?_, modular hw h⟩
  rw [← ho]
  exact_mod_cast Int.toNat_of_nonneg h.le

def pre (u : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ range j, u k

theorem pre_same {i j : ℕ} (h : j ≠ i+1) (u : ℕ → ℝ) :
    pre (mix i u) j = pre u j := by
  rcases lt_or_gt_of_ne h with h|h
  · apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    exact ite_eq_right (by omega)
  · unfold pre
    rw [moving_pair u (mix i u) h (fun j hj hj' => by simp [mix,hj,hj'])]
    simp [mix]

theorem pre_mix (i : ℕ) (u : ℕ → ℝ) :
    pre (mix i u) (i+1) = (pre u i + pre u (i+2))/2 := by
  rw [show pre (mix i u) (i+1) = pre (mix i u) i + mix i u i from sum_range_succ _ _,
    pre_same (by omega)]
  simp [mix,pre,sum_range_succ]
  ring

theorem pre_zero (u : ℕ → ℝ) : pre u 0 = 0 := by simp [pre]

theorem pre_one (u : ℕ → ℝ) : pre u 1 = u 0 := by simp [pre]

/-- A list of moves improves every bound at an index that it visits.
The older envelope must be concave at the visited indices. -/
theorem pre_pass (w : List ℕ) (F : ℕ → ℝ)
    (hc : ∀ i ∈ w, (F i + F (i+2))/2 ≤ F (i+1))
    (u : ℕ → ℝ) (hu : ∀ i, pre u i ≤ F i) :
    (∀ i, pre (run w u) i ≤ F i) ∧
    ∀ i ∈ w, pre (run w u) (i+1) ≤ (F i + F (i+2))/2 := by
  induction w generalizing u with
  | nil => exact ⟨hu,by simp⟩
  | cons i w ih =>
    have hi : pre (mix i u) (i+1) ≤ (F i + F (i+2))/2 := by
      rw [pre_mix]
      exact div_le_div_of_nonneg_right (add_le_add (hu _) (hu _)) (by norm_num)
    have hm : ∀ j, pre (mix i u) j ≤ F j := by
      intro j
      by_cases hj : j = i+1
      · exact hj ▸ hi.trans (hc i (by simp))
      · simpa only [pre_same hj] using hu j
    rw [run]
    obtain ⟨ha,hb⟩ := ih (fun k hk => hc k (by simp [hk])) _ hm
    refine ⟨ha,fun j hj => ?_⟩
    by_cases h : j ∈ w
    · exact hb j h
    have he : j = i := (List.mem_cons.mp hj).resolve_right h
    subst j
    suffices hh : ∀ v : ℕ → ℝ, pre (run w v) (i+1) = pre v (i+1) by
      rw [hh]
      exact hi
    clear ha hb hc ih hj
    induction w with
    | nil => exact fun _ => rfl
    | cons k w ih =>
      intro v
      rw [run,ih (fun h' => h (List.mem_cons_of_mem k h')),pre_same (by simp at h; omega)]

end Astra963.Sweep
