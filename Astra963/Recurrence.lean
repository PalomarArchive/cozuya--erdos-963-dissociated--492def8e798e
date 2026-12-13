module

public import Astra963.Binary

/-! Quantitative iteration of the capacity bound. -/

@[expose] public section

namespace Astra963.Rec

def tier (h : ℕ) := Nat.log 2 h / 3
def tail (h : ℕ) := 48*(tier h+1)

def saving : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, h => tier h + if tier h < 7 then 0 else saving d (tail h)

def overhead : ℕ → ℕ → ℕ
  | 0, _ => 2^76
  | d+1, h => 2^20*(tier h+1)*(if tier h < 7 then 2^76 else overhead d (tail h))

theorem overhead_pos (d h : ℕ) : 0 < overhead d h := by
  induction d generalizing h with
  | zero => simp [overhead]
  | succ d ih =>
    rw [overhead]
    split
    · positivity
    · exact mul_pos (by positivity) (ih _)

private theorem room {k : ℕ} (hk : 7 ≤ k) : 48*(k+1) < 2^(k+2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1+2 = k+2+1 by omega,pow_succ]
    omega

theorem tail_tier {h : ℕ} (hk : 7 ≤ tier h) : 2 * tier (tail h) ≤ tier h := by
  have ht : 0 < tail h := by unfold tail; positivity
  have hl := (Nat.log_lt_iff_lt_pow (by decide) ht.ne').mpr (room hk)
  unfold tier tail at *
  omega

theorem saving_le (d h : ℕ) : saving d h ≤ 2 * tier h := by
  induction d generalizing h with
  | zero => simp [saving]
  | succ d ih =>
    rw [saving]
    split
    · omega
    · have := (ih (tail h)).trans (tail_tier (by omega))
      omega

private theorem step_estimate {h k r q t C B D : ℕ} (hk : 7 ≤ k)
    (hu : h ≤ 2^(3*(k+1))) (hh : t+r = h) (ht : t = 48*(k+1))
    (hq : 2^(k-1)*q ≤ 2*2^r)
    (hB : 0 < B) (hD : D ≤ k) (hC : 2^D*C ≤ B*2^t) :
    2^(k+D)*stepCost h r ((t+1)*q) C ≤ (2^20*(k+1)*B)*2^h := by
  have hr : 0 < h := by omega
  have hq' : 2^k*q ≤ 4*2^r := by
    rw [show 2^k = 2^(k-1)*2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],mul_right_comm]
    omega
  have he : 2^D * (2*h*((4*r+1)*(65536*(2*h)^12))) ≤ B*2^t := by
    calc
      _ ≤ 2^D * (2*h*((5*h)*(65536*(2*h)^12))) := by gcongr; omega
      _ ≤ 2^D * (2^32*h^14) := by
        apply Nat.mul_le_mul_left
        rw [show 2*h*(5*h*(65536*(2*h)^12)) = 2684354560*h^14 by ring]
        gcongr; norm_num
      _ ≤ 2^D * (2^32*(2^(3*(k+1)))^14) := by gcongr
      _ ≤ 2^t := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hB
  have hm : 4096*(2^D*C) + 2^D * (2*h*((4*r+1)*(65536*(2*h)^12))) ≤
      4097*(B*2^t) := by omega
  calc
    _ = (2^k*q)*(t+1)*(4096*(2^D*C)+2^D*(2*h*((4*r+1)*(65536*(2*h)^12)))) := by
      unfold stepCost
      rw [pow_add]
      ring
    _ ≤ (4*2^r)*(49*(k+1))*(4097*(B*2^t)) := by gcongr; omega
    _ = 803012*(k+1)*B*2^h := by rw [← hh,pow_add]; ring
    _ ≤ _ := by gcongr; norm_num

private theorem iterate {h C B D : ℕ} (hk : 7 ≤ tier h) (hB : 0 < B)
    (hD : D ≤ tier h) (hu : Capacity (tail h) C)
    (hC : 2^D*C ≤ B*2^tail h) :
    ∃ C' : ℕ, Capacity h C' ∧ 2^(tier h+D)*C' ≤ 2^20*(tier h+1)*B*2^h := by
  let k := tier h
  let t := tail h
  let r := h - t
  have hh : h ≠ 0 := by intro he; simp [tier,he] at hk
  have hl : 2^(3*k) ≤ h :=
    (Nat.le_log_iff_pow_le (by decide) hh).mp (by unfold k tier; omega)
  have hup : h ≤ 2^(3*(k+1)) :=
    ((Nat.log_lt_iff_lt_pow (by decide) hh).mp (by unfold k tier; omega)).le
  have ht : 0 < t := by unfold t tail; positivity
  have ht' : t < 2^(k+2) := room hk
  have he : 2^(k+2) ≤ 2^(3*(k-1)) := by
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  rw [show 3*k = 3*(k-1)+3 by unfold k; omega, pow_add] at hl
  have hr : 0 < r := by unfold r; omega
  have hc : (2^(k-1))^3 ≤ r := by rw [← pow_mul,mul_comm _ 3]; unfold r; omega
  have h₂ : 2 ≤ 2^(k-1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ k-1 by unfold k; omega)
  obtain ⟨q,b,hq,hq',hb,hb'⟩ := good_of_cube h₂ hc
  have hsum : t+r = h := by unfold r; omega
  refine ⟨stepCost h r ((t+1)*q) C,?_,step_estimate hk hup hsum rfl hq' hB hD hC⟩
  have hu' : Capacity (t+r) (stepCost (t+r) r ((t+1)*q) C) := hu.step ht hr hq b hb' hb
  rwa [hsum] at hu'

/-- A finite bound for every number of iterations, including zero. -/
theorem capacity (d h : ℕ) :
    ∃ C : ℕ, Capacity h C ∧ 2^saving d h*C ≤ overhead d h*2^h := by
  induction d generalizing h with
  | zero => exact ⟨_,capacity_binary h,by simp [saving,overhead]⟩
  | succ d ih =>
    rw [saving,overhead]
    by_cases hk : tier h < 7
    · rw [ite_eq_left hk,ite_eq_left hk,add_zero]
      refine ⟨_,capacity_binary h,?_⟩
      rw [← mul_assoc]
      have h' : 2^tier h ≤ 2^20*(tier h+1) := le_trans
        (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      gcongr
    · rw [ite_eq_right hk,ite_eq_right hk]
      obtain ⟨C,hu,hC⟩ := ih (tail h)
      have hD := (saving_le d (tail h)).trans (tail_tier (by omega))
      exact iterate (by omega) (overhead_pos d (tail h)) hD hu hC

end Astra963.Rec
