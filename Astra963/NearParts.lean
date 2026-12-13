module

public import Astra963.NearMajorant

/-! Numerical certificates on a finite partition. A part records an upper
bound in millionths in the scaled coordinate. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

structure Part (f : ℝ → ℝ) (s l u : ℝ) (n : ℕ) : Prop where
  ord : l/s ≤ u/s
  bound : seg (l/s) (u/s) f ≤ ((n:ℝ)/1000000)/s

lemma Part.join {f : ℝ → ℝ} {s l m u : ℝ} {n k : ℕ}
    (h : Part f s l m n) (h' : Part f s m u k) : Part f s l u (n+k) := by
  refine ⟨h.ord.trans h'.ord,?_⟩
  rw [← seg_join h.ord h'.ord, Nat.cast_add,add_div,add_div]
  exact add_le_add h.bound h'.bound

lemma quad_min {A b c : ℝ} {k : ℕ} (ha : 0 < A)
    (hl : 2*A*((k:ℝ)-1)+b ≤ 0) (hu : 0 ≤ 2*A*k+b) (hk : 0 ≤ quad A b c k)
    (z : ℕ) : 0 ≤ quad A b c z := by
  apply hk.trans
  unfold quad
  rcases lt_trichotomy z k with h|rfl|h
  · have hz : (z:ℝ)+1 ≤ k := by exact_mod_cast h
    have h₁ : A*((z:ℝ)+k-1)+b ≤ 0 := by nlinarith
    linarith only [mul_nonneg_of_nonpos_of_nonpos (by linarith : (z:ℝ)-k ≤ 0) h₁]
  · exact le_rfl
  have hz : (k:ℝ)+1 ≤ z := by exact_mod_cast h
  have h₁ : 0 ≤ A*((z:ℝ)+k-1)+b := by nlinarith
  linarith only [mul_nonneg (by linarith : 0 ≤ (z:ℝ)-k) h₁]

lemma trim_anti {l x : ℝ} (h : l ≤ x) (z : ℕ) : trim x z ≤ trim l z := by
  have hw := (w_bounds z).1
  have ht := mul_le_mul_of_nonneg_right h hw
  unfold trim
  split_ifs <;> linarith

def lastD : ℝ := 128*(773/1000)

def LastCheck (l u A b c : ℝ) (k n : ℕ) : Prop :=
  0 ≤ l ∧ l ≤ u ∧ u ≤ 1 ∧ 0 < A ∧ b^2 ≤ 4*A*c ∧ A*(lastD*u^2)^2 ≤ 4 ∧
  2*A*((k:ℝ)-1)+b ≤ 0 ∧ 0 ≤ 2*A*k+b ∧ 0 ≤ quad A b c k ∧
  trim l 0 ≤ quad A b c 0 ∧ trim l 1 ≤ quad A b c 1 ∧ trim l 2 ≤ quad A b c 2 ∧
  trim l 3 ≤ quad A b c 3 ∧ trim l 4 ≤ quad A b c 4 ∧
  integralQ A b c lastD l u ≤ (n:ℝ)/1000000

variable {S : Finset ℕ} {j H : ℕ} {A b c l u : ℝ} {k n : ℕ}

lemma last_part (hs : Setup j S) (hL : 2 ≤ width .last H)
    (hD : target .last S.card (width .last H) = lastD)
    (h : LastCheck l u A b c k n) : Part (mainCost .last S j H) 1 l u n := by
  obtain ⟨hl,hlu,hu,ha,hd,he,hm,hp,hn,h₀,h₁,h₂,h₃,h₄,hq⟩ := h
  have hg (x) (hx : l ≤ x) (_ : x < u) (z : ℕ) : pay .last x z ≤ quad A b c z := by
    apply (trim_anti hx z).trans
    by_cases hz : 5 ≤ z
    · simp only [trim,w_zero hz,ite_self]
      exact quad_min ha hm hp hn z
    interval_cases z <;> norm_num <;> assumption
  constructor
  · simpa only [div_one] using hlu
  simpa only [div_one] using (segment_bound hs hL hD hl hlu hu ha hd he hg).trans hq

def firstA (k : ℕ) : ℝ := 1 / (k*((k:ℝ)+1))
def firstB (k : ℕ) : ℝ := -2 / ((k:ℝ)+1)

lemma first_quad (h : ℝ) (hk : 0 < k) (z : ℕ) :
    pay .early h z ≤ quad (firstA k) (firstB k) 1 z := by
  have hp : 0 < firstA k := by unfold firstA; positivity
  have he : 2*firstA k*k + firstB k = 0 := by
    unfold firstA firstB
    field_simp
    ring
  have hl : 2*firstA k*((k:ℝ)-1) + firstB k ≤ 0 := by linarith
  have hm : 0 ≤ quad (firstA k) (firstB k) 1 k := by
    apply le_of_eq
    unfold quad firstA firstB
    field_simp
    ring
  by_cases hz : z = 0
  · simp [pay,quad,hz]
  simpa only [pay,ite_eq_right hz] using quad_min hp hl he.ge hm z

def FirstCheck (l u : ℝ) (k n : ℕ) : Prop :=
  0 ≤ l ∧ l ≤ u ∧ u ≤ 4 ∧ 0 < k ∧
    (firstB k)^2 ≤ 4*firstA k*1 ∧ firstA k * (u^2)^2 ≤ 1 ∧
    integralQ (firstA k) (firstB k) 1 1 l u ≤ (n:ℝ)/1000000

lemma first_part (hs : Setup j S) (hL : 2 ≤ width .early H) {s : ℝ}
    (hD : target .early S.card (width .early H) = s^2) (hs' : 4 ≤ s)
    (h : FirstCheck l u k n) : Part (mainCost .early S j H) s l u n := by
  obtain ⟨hl,hlu,hu,hk,hd,he,hq⟩ := h
  have sp : 0 < s := by linarith
  have hh := div_le_div_of_nonneg_right hlu sp.le
  have hh' := (div_le_one sp).mpr (hu.trans hs')
  have ha : 0 < firstA k := by unfold firstA; positivity
  have ht : firstA k * (s^2*(u/s)^2)^2 ≤ factor .early := by
    rw [← mul_pow,mul_div_cancel₀ _ sp.ne']
    exact he
  refine ⟨hh,(segment_bound hs hL hD (div_nonneg hl sp.le) hh hh' ha hd ht
    (fun x _ _ => first_quad x hk)).trans ?_⟩
  apply le_trans _ (div_le_div_of_nonneg_right hq sp.le)
  apply le_of_eq
  unfold integralQ
  field_simp

end Astra963.Near
