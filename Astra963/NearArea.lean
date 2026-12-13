module

public import Astra963.NearMean
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Averages of mesh samples j/J, with j from 0 through J-1.
Only finite sums pass between this mesh and the two random phases. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset Filter Topology

def node (J j : ℕ) := (j:ℝ) / J

lemma node_nn (J j) : 0 ≤ node J j := by unfold node; positivity

lemma node_lt {J j} (hj : j ∈ range J) : node J j < 1 := by
  have h := mem_range.mp hj
  have : 0 < J := by omega
  rw [node,div_lt_one (by positivity)]
  exact_mod_cast h

def grid (J : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ j ∈ range J, f (node J j)) / (J:ℝ)
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib,add_div]
  map_smul' c f := by simp only [Pi.smul_apply,smul_eq_mul, ← mul_sum,mul_div_assoc,RingHom.id_apply]

lemma grid_eq (J : ℕ) (f : ℝ → ℝ) : grid J f = (∑ j ∈ range J, f (node J j))/(J:ℝ) := rfl

lemma grid_mono {J : ℕ} {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → x < 1 → f x ≤ g x) :
    grid J f ≤ grid J g :=
  div_le_div_of_nonneg_right (sum_le_sum fun j hj => h _ (node_nn J j) (node_lt hj))
    (Nat.cast_nonneg _)

lemma grid_const {J : ℕ} (hj : 0 < J) (c : ℝ) : grid J (fun _ => c) = c := by
  simp [grid_eq]
  field_simp

private def fine := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
private instance : fine.NeBot := by unfold fine; infer_instance
private lemma fine_le : fine ≤ atTop := Ultrafilter.of_le _

@[no_expose] def area : (ℝ → ℝ) →ₗ[ℝ] ℝ := (extend_limit fine grid).choose

lemma area_of_tendsto {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun J => grid J f) atTop (𝓝 c)) : area f = c :=
  (extend_limit fine grid).choose_spec f c (h.mono_left fine_le)

private lemma grid_lim {f : ℝ → ℝ} (hb : Bd f) :
    Tendsto (fun J => grid J f) fine (𝓝 (area f)) := by
  obtain ⟨B,hB⟩ := hb
  have hi : (Ultrafilter.map (fun J => grid J f) (Ultrafilter.of (atTop : Filter ℕ)) : Filter ℝ)
      ≤ 𝓟 (Set.Icc (-B) B) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    apply fine_le
    filter_upwards [eventually_gt_atTop 0] with J hj
    exact ⟨(grid_const hj (-B)).symm.le.trans (grid_mono fun x _ _ => (abs_le.mp (hB x)).1),
      (grid_mono (g:=fun _ => B) fun x _ _ => (abs_le.mp (hB x)).2).trans (grid_const hj B).le⟩
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ hi
  rw [Ultrafilter.coe_map] at hc
  rw [show area f = c from (extend_limit fine grid).choose_spec f c hc]
  exact hc

lemma area_mono {f g : ℝ → ℝ} (hf : Bd f) (hg : Bd g) (h : ∀ x, 0 ≤ x → x < 1 → f x ≤ g x) :
    area f ≤ area g :=
  le_of_tendsto_of_tendsto (grid_lim hf) (grid_lim hg) (Eventually.of_forall fun _ => grid_mono h)

theorem grid_exists {f : ℝ → ℝ} (hb : Bd f) (h : area f < 1) : ∃ J, 0 < J ∧ grid J f < 1 := by
  by_contra! h'
  exact h.not_ge (ge_of_tendsto (grid_lim hb)
    ((eventually_gt_atTop 0).filter_mono fine_le |>.mono h'))

def cut (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) := if a ≤ x ∧ x < b then f x else 0
def seg (a b : ℝ) (f : ℝ → ℝ) := area (cut a b f)

variable {a b c : ℝ}

lemma seg_full (f : ℝ → ℝ) : seg 0 1 f = area f := by
  have he : ∀ J, grid J (cut 0 1 f - f) = 0 := by
    intro J
    rw [grid_eq,sum_eq_zero,zero_div]
    intro j hj
    simp only [Pi.sub_apply,cut,ite_eq_left (And.intro (node_nn J j) (node_lt hj)),sub_self]
  have h := area_of_tendsto (f:=cut 0 1 f - f) (c:=0) (by simp_rw [he]; exact tendsto_const_nhds)
  exact sub_eq_zero.mp ((map_sub area _ _).symm.trans h)

lemma seg_join (hab : a ≤ b) (hbc : b ≤ c) (f : ℝ → ℝ) :
    seg a b f + seg b c f = seg a c f := by
  unfold seg
  rw [← map_add]
  congr 1
  funext x
  simp only [Pi.add_apply,cut]
  split_ifs <;> try simp
  all_goals first | linarith | grind

lemma seg_add (a b : ℝ) (f g : ℝ → ℝ) :
    seg a b (fun x => f x + g x) = seg a b f + seg a b g := by
  unfold seg
  rw [← map_add]
  congr 1
  funext x
  simp only [Pi.add_apply,cut]
  split <;> simp

lemma seg_sub (a b : ℝ) (f g : ℝ → ℝ) :
    seg a b (fun x => f x - g x) = seg a b f - seg a b g := by
  unfold seg
  rw [← map_sub]
  congr 1
  funext x
  simp only [Pi.sub_apply,cut]
  split <;> simp

lemma seg_mul (a b c : ℝ) (f : ℝ → ℝ) :
    seg a b (fun x => c*f x) = c*seg a b f := by
  unfold seg
  change _ = c • area (cut a b f)
  rw [← map_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,cut]
  split <;> simp

def LocalBd (a b : ℝ) (f : ℝ → ℝ) := ∃ B : ℝ, 0 ≤ B ∧ ∀ x, a ≤ x → x < b → |f x| ≤ B

lemma Bd.localize {f : ℝ → ℝ} (hf : Bd f) (a b : ℝ) : LocalBd a b f := by
  obtain ⟨B,hB⟩ := hf
  exact ⟨B,(abs_nonneg _).trans (hB 0),fun x _ _ => hB x⟩

lemma LocalBd.cut {f : ℝ → ℝ} (h : LocalBd a b f) : Bd (Near.cut a b f) := by
  obtain ⟨B,hp,hB⟩ := h
  refine ⟨B,fun x => ?_⟩
  unfold Near.cut
  split
  next h => exact hB x h.1 h.2
  simpa using hp

lemma seg_mono {f g : ℝ → ℝ} (hf : LocalBd a b f) (hg : LocalBd a b g)
    (h : ∀ x, a ≤ x → x < b → f x ≤ g x) : seg a b f ≤ seg a b g := by
  apply area_mono hf.cut hg.cut
  intro x _ _
  unfold cut
  split
  next hx => exact h x hx.1 hx.2
  exact le_rfl

lemma seg_congr {f g : ℝ → ℝ} (h : ∀ x, a ≤ x → x < b → f x = g x) : seg a b f = seg a b g := by
  unfold seg
  congr 1
  funext x
  unfold cut
  split
  next hx => exact h x hx.1 hx.2
  rfl

end Astra963.Near
