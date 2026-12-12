module

public import Astra963.Ladder

/-! Quadratic upper profiles for prefix sums, with a linear interpolation
during the transition from width L to L+1. -/

@[expose] public section

noncomputable section
namespace Astra963.Sweep

def curve (L i : ℕ) : ℝ := if i ≤ L then 1-(((L:ℝ)-i)/L)^2 else 1

def interp (L j i : ℕ) : ℝ :=
  (((L:ℝ)+2-j)*curve L i + j*curve (L+1) i)/(L+2)

private theorem curve_step {L i : ℕ} (hL : 2 ≤ L) :
    curve L i - curve (L+1) i ≤ ((L:ℝ)+2)/(2*((L:ℝ)+1)^2) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  have hc : 1/(2*(L:ℝ)+1) ≤ (L+2:ℝ)/(2*(L+1)^2) := by
    field_simp
    nlinarith
  apply le_trans _ hc
  by_cases hi : i ≤ L
  · simp only [curve,hi,show i ≤ L+1 by omega,ite_true]
    push_cast
    field_simp
    nlinarith only [sq_nonneg (((L:ℝ)+1)*L - (2*L+1)*i)]
  · have h : curve (L+1) i = 1 := by
      unfold curve
      split
      · rw [show i=L+1 by omega];simp
      · rfl
    rw [h,curve,ite_eq_right hi,sub_self]
    positivity

private theorem curve_drop {L i : ℕ} (hi : i < L) :
    (curve L i + curve L (i+2))/2 + 1/(2*(L:ℝ)^2) ≤ curve L (i+1) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  simp only [curve,show i ≤ L by omega,show i+1 ≤ L by omega,ite_true]
  split
  · push_cast
    field_simp
    linarith
  · rw [show L = i+1 by omega]
    push_cast
    field_simp
    linarith

theorem interp_drop {L i j : ℕ} (hL : 2 ≤ L) (hi : i < L) (hj : j < L+2) :
    (interp L j i + interp L j (i+2))/2 ≤ interp L (j+1) (i+1) ∧
    interp L (j+1) (i+1) ≤ interp L j (i+1) := by
  have hp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hn : (j:ℝ) < L+2 := by exact_mod_cast hj
  have hx : 1/(2*((L:ℝ)+1)^2) ≤ 1/(2*(L:ℝ)^2) := by
    gcongr
    linarith
  have h₁ := curve_drop hi
  have h₂ := curve_drop (i := i) (L := L+1) (by omega)
  have h₃ := curve_step (i := i+1) hL
  push_cast at h₂
  have h₄ : curve (L+1) (i+1) ≤ curve L (i+1) := by
    simp only [curve,show i+1≤L by omega,show i+1≤L+1 by omega,ite_true]
    refine sub_le_sub_left ?_ _
    have h : (i:ℝ)+1 ≤ L := by exact_mod_cast (show i+1≤L by omega)
    push_cast
    have hs : 0 ≤ ((L:ℝ)-((i:ℝ)+1))/L := div_nonneg (by linarith) hp.le
    apply pow_le_pow_left₀ hs
    field_simp
    linarith
  unfold interp
  push_cast
  constructor
  · have ht := mul_le_mul_of_nonneg_left (h₁.trans' (add_le_add le_rfl hx))
      (show 0 ≤ (L:ℝ)+2-j by linarith)
    have hu := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg j)
    rw [div_eq_mul_one_div ((L:ℝ)+2)] at h₃
    rw [← add_div, div_right_comm, div_le_div_iff_of_pos_right (by positivity)]
    linarith only [ht,hu,h₃]
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith

theorem interp_out {L i : ℕ} (hi : i = 0 ∨ L < i) (hL : 2 ≤ L) (j : ℕ) :
    interp L j i = interp L (j+1) i := by
  have h : curve (L+1) i = curve L i := by
    rcases hi with h|h
    · subst i
      simp [curve,show L≠0 by omega,show (L:ℝ)+1≠0 by positivity]
    · by_cases he : i = L+1
      · subst i; simp [curve]
      · simp [curve,show ¬i≤L by omega,show ¬i≤L+1 by omega]
  unfold interp
  rw [h]
  push_cast
  ring

theorem interp_base (L i : ℕ) : interp L 0 i = curve L i := by
  unfold interp
  simp
  field_simp

theorem interp_final (L i : ℕ) : interp L (L+2) i = curve (L+1) i := by
  unfold interp
  push_cast
  rw [sub_self,zero_mul,zero_add]
  field_simp

theorem pre_stages {L j : ℕ} (hL : 2 ≤ L) (hj : j ≤ L+2)
    {u : ℕ → ℝ} (hu : ∀ i, pre u i ≤ curve L i) (i : ℕ) :
    pre (run (passes L j) u) i ≤ interp L j i := by
  induction j generalizing i with
  | zero =>
    rw [interp_base]
    exact hu _
  | succ j ih =>
    rw [passes,run_append]
    have hm : ∀ k, k ∈ updown 0 (L-2) ↔ k < L := by
      intro k; rw [updown_mem]; omega
    have hc : ∀ k ∈ updown 0 (L-2),
        (interp L j k + interp L j (k+2))/2 ≤ interp L j (k+1) := by
      intro k hk
      obtain ⟨h₁,h₂⟩ := interp_drop hL ((hm k).mp hk) hj
      exact h₁.trans h₂
    obtain ⟨ha,hb⟩ := pre_pass _ _ hc _ (ih (by omega))
    by_cases h : i = 0 ∨ L < i
    · rw [←interp_out h hL]; exact ha i
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (hb k ((hm k).mpr (by omega))).trans (interp_drop hL (by omega) hj).1

theorem pre_circuit (n i : ℕ) :
    pre (run (0::circuit n) unit) i ≤ curve (n+2) i := by
  induction n generalizing i with
  | zero =>
    change pre (mix 0 unit) i ≤ curve 2 i
    by_cases hi : i = 0
    · subst i; norm_num [pre_zero,curve]
    by_cases hh : i = 1
    · subst i; norm_num [pre_one,mix,unit,unitZ,curve]
    rw [pre_same (i:=0) (by omega)]
    have he : pre unit i = 1 := by
      simp [pre,unit,unitZ,Finset.mem_range,hi]
    rw [he]
    by_cases h₂ : i = 2
    · subst i; norm_num [curve]
    simp [curve, show ¬i ≤ 2 by omega]
  | succ n ih =>
    rw [circuit,←List.cons_append,run_append]
    have h := pre_stages (L:=n+2) (by omega) (le_refl _) ih i
    rw [interp_final] at h
    exact h

theorem head_bound (n : ℕ) : ((n:ℝ)+2) * run (0::circuit n) unit 0 ≤ 2 := by
  have h := pre_circuit n 1
  rw [pre_one,curve,ite_eq_left (by omega)] at h
  push_cast at h
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  field_simp
  linarith

end Astra963.Sweep

