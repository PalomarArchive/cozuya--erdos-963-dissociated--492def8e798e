module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Ultrafilter
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-! A translation-invariant average for bounded functions. Finite moving
averages in finitely many directions, followed by an ultrafilter limit.
We extend the linear map for convenience. Only bounded functions are used
when invoking positivity or invariance. No measurability hypotheses are needed. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset Filter Topology

variable {G : Type} [AddCommGroup G]

def Bd {α : Type} (f : α → ℝ) : Prop := ∃ B, ∀ x, |f x| ≤ B

namespace Bd
variable {α : Type} {f g : α → ℝ}

lemma of_bounds {b : ℝ} (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ b) : Bd f :=
  ⟨b, fun x => (abs_of_nonneg (hf x)).le.trans (hf' x)⟩

lemma const (c : ℝ) : Bd (fun _ : α => c) := ⟨|c|,fun _ => le_rfl⟩

lemma add (hf : Bd f) (hg : Bd g) : Bd (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x => (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

lemma sub (hf : Bd f) (hg : Bd g) : Bd (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x => (abs_sub _ _).trans (add_le_add (ha x) (hb x))⟩

lemma mul (hf : Bd f) (hg : Bd g) : Bd (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a*b,fun x => by rw [abs_mul]; exact mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x))⟩

lemma sq (hf : Bd f) : Bd (fun x => (f x)^2) := by simpa only [pow_two] using hf.mul hf

lemma sum {ι : Type*} {s : Finset ι} {F : ι → α → ℝ}
    (h : ∀ i ∈ s, Bd (F i)) : Bd (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Bd

private structure Sample (G : Type) where
  val : (G → ℝ) →ₗ[ℝ] ℝ
  constant : ∀ c, val (fun _ => c) = c
  mono : ∀ f g, (∀ x, f x ≤ g x) → val f ≤ val g

private def smooth (m : Sample G) (t : G) (n : ℕ) (hn : 0 < n) : Sample G where
  val := {
    toFun := fun f => (∑ j ∈ range n, m.val (fun x => f (x+j • t))) / (n:ℝ)
    map_add' := by
      intro f g
      simp only [Pi.add_apply, ← Pi.add_def, map_add, sum_add_distrib,add_div]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply,RingHom.id_apply, smul_eq_mul,← mul_div_assoc,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      exact m.val.map_smul c (fun x => f (x+i • t))
  }
  constant := by
    intro c
    simp [m.constant]
    field_simp
  mono := by
    intro f g h
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum fun j _ => m.mono _ _ (fun x => h _)

private def Approx (m : Sample G) (n : ℕ) (t : G) : Prop :=
  ∀ (f : G → ℝ) B, (∀ x, |f x| ≤ B) →
    |m.val (fun x => f (x + t)) - m.val f| ≤ 2*B/n

private lemma step_same (m : Sample G) (t : G) (n : ℕ) (hn : 0 < n) :
    Approx (smooth m t n hn) n t := by
  intro f B h
  let a := fun j : ℕ => m.val (fun x => f (x+j • t))
  have he : (smooth m t n hn).val (fun x => f (x + t)) - (smooth m t n hn).val f =
      (a n - a 0) / n := by
    change ((∑ j ∈ range n, m.val fun x => f (x+j • t+t)) / (n:ℝ)) -
      (∑ j ∈ range n, a j) / (n:ℝ) = _
    rw [← sub_div,← sum_sub_distrib,← sum_range_sub a n]
    simp only [a,add_smul,one_smul,add_assoc]
  have ha (j : ℕ) : |a j| ≤ B := by
    apply abs_le.mpr
    constructor
    · exact (m.constant (-B)).symm.le.trans (m.mono _ _ fun x => (abs_le.mp (h _)).1)
    · exact (m.mono _ (fun _ => B) fun x => (abs_le.mp (h _)).2).trans (m.constant B).le
  rw [he, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (by linarith [ha n,ha 0,abs_sub (a n) (a 0)]) (by positivity)

private lemma step_keep (m : Sample G) (t s : G) (n : ℕ) (hn : 0 < n)
    (h : Approx m n s) : Approx (smooth m t n hn) n s := by
  intro f B hf
  change |((∑ j ∈ range n, m.val fun x => f (x+j • t+s)) / (n:ℝ)) -
    (∑ j ∈ range n, m.val fun x => f (x+j • t)) / (n:ℝ)| ≤ _
  rw [← sub_div,← sum_sub_distrib,abs_div,Nat.abs_cast]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)).trans
  have hp : 0 < (n:ℝ) := by positivity
  rw [div_le_iff₀ hp, mul_comm _ (n:ℝ)]
  apply le_trans _ (le_of_eq (show ∑ _j ∈ range n, 2*B/n = (n:ℝ)*(2*B/n) by simp))
  apply sum_le_sum
  intro j _
  simp_rw [add_right_comm _ (j • t) s]
  exact h (fun x => f (x+j • t)) B (fun x => hf _)

private theorem samples (F : Finset G) (n : ℕ) (hn : 0 < n) :
    ∃ m : Sample G, ∀ t ∈ F, Approx m n t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨⟨LinearMap.proj 0,fun _ => rfl,fun _ _ h => h 0⟩, by simp⟩
  | @insert t S _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨smooth m t n hn, ?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|h
    · exact step_same _ _ _ _
    · exact step_keep _ _ _ _ _ (hm s h)


lemma extend_limit {X ι : Type} (l : Filter ι) [l.NeBot] (m : ι → (X → ℝ) →ₗ[ℝ] ℝ) :
    ∃ E : (X → ℝ) →ₗ[ℝ] ℝ, ∀ f c, Tendsto (fun i => m i f) l (𝓝 c) → E f = c := by
  let P : Submodule ℝ (X → ℝ) := {
    carrier := {f | ∃ c, Tendsto (fun i => m i f) l (𝓝 c)}
    add_mem' := by
      rintro f g ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by simpa only [map_add] using (ha.add hb)⟩
    zero_mem' := ⟨0,by simp⟩
    smul_mem' := by
      rintro c f ⟨a,ha⟩
      exact ⟨c*a,by simpa only [map_smul,smul_eq_mul] using (ha.const_mul c)⟩
  }
  have lim (f : P) : ∃ c, Tendsto (fun i => m i f.val) l (𝓝 c) := f.property
  choose a ha using lim
  let F : P →ₗ[ℝ] ℝ := {
    toFun := a
    map_add' := by
      intro f g
      exact tendsto_nhds_unique (ha (f+g))
        (by simpa only [Submodule.coe_add, map_add] using ((ha f).add (ha g)))
    map_smul' := by
      intro c f
      exact tendsto_nhds_unique (ha (c • f))
        (by simpa only [Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,RingHom.id_apply]
          using ((ha f).const_mul c))
  }
  obtain ⟨E,hE⟩ := F.exists_extend
  refine ⟨E,fun f c hc => ?_⟩
  have h : f ∈ P := ⟨c,hc⟩
  have he : E f = a ⟨f,h⟩ := LinearMap.congr_fun hE ⟨f,h⟩
  exact he.trans (tendsto_nhds_unique (ha _) hc)

private structure Mean (G : Type) [AddCommGroup G] where
  val : (G → ℝ) →ₗ[ℝ] ℝ
  constant : ∀ c, val (fun _ => c) = c
  mono : ∀ f g, Bd f → Bd g → (∀ x, f x ≤ g x) → val f ≤ val g
  shift : ∀ f, Bd f → ∀ t, val (fun x => f (x+t)) = val f

private theorem mean_exists (G : Type) [AddCommGroup G] : Nonempty (Mean G) := by
  classical
  let ι := Finset G × ℕ
  have h (i : ι) := samples i.1 (i.2+1) (by omega)
  choose m hm using h
  let U := Ultrafilter.of (atTop : Filter ι)
  let L := (U : Filter ι)
  have hU : L ≤ atTop := Ultrafilter.of_le _
  obtain ⟨E,he⟩ := extend_limit L (fun i => (m i).val)
  have lim (f) (hf : Bd f) : Tendsto (fun i => (m i).val f) L (𝓝 (E f)) := by
    obtain ⟨B,hB⟩ := hf
    have hi : (Ultrafilter.map (fun i => (m i).val f) U : Filter ℝ) ≤
        𝓟 (Set.Icc (-B) B) := by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      apply Eventually.of_forall
      intro i
      exact ⟨((m i).constant _).symm.le.trans
        ((m i).mono _ _ fun x => (abs_le.mp (hB x)).1),
        ((m i).mono _ (fun _ => B) fun x => (abs_le.mp (hB x)).2).trans ((m i).constant _).le⟩
    obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ hi
    rw [Ultrafilter.coe_map] at hc
    rw [he f c hc]
    exact hc
  refine ⟨⟨E,?_,?_,?_⟩⟩
  · intro c
    exact tendsto_nhds_unique (lim _ (Bd.const c)) (by simp only [Sample.constant]; exact tendsto_const_nhds)
  · intro f g hf hg hfg
    exact le_of_tendsto_of_tendsto (lim _ hf) (lim _ hg) (Eventually.of_forall
      fun i => (m i).mono _ _ hfg)
  intro f hf t
  obtain ⟨B,hB⟩ := hf
  let g := fun x => f (x+t)
  have hl := ((lim g ⟨B,fun _ => hB _⟩).sub (lim f ⟨B,hB⟩)).abs
  change E g = E f
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*B/|E g-E f|)
  rw [div_lt_iff₀ hp] at hk
  have hu : |E g-E f| * (k:ℝ) ≤ 2*B := by
    apply le_of_tendsto (hl.mul_const (k:ℝ))
    filter_upwards [(eventually_ge_atTop (({t},k) : ι)).filter_mono hU] with i hi
    have h₁ : t ∈ i.1 := hi.1 (mem_singleton_self _)
    have h₂ : (k:ℝ) ≤ ↑(i.2+1) := by exact_mod_cast hi.2.trans (Nat.le_succ _)
    exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans
      ((le_div_iff₀ (by positivity : 0 < ((i.2+1 : ℕ):ℝ))).mp (hm i t h₁ f B hB))
  exact hk.not_ge (by rwa [mul_comm] at hu)

@[no_expose] def av : (G → ℝ) →ₗ[ℝ] ℝ := (Classical.choice (mean_exists G)).val

@[simp] lemma av_const (c : ℝ) : av (G:=G) (fun _ => c) = c :=
  (Classical.choice (mean_exists G)).constant c

lemma av_mono {f g : G → ℝ} (hf : Bd f) (hg : Bd g) (h : ∀ x, f x ≤ g x) :
    av f ≤ av g := (Classical.choice (mean_exists G)).mono _ _ hf hg h

lemma av_shift {f : G → ℝ} (hf : Bd f) (t : G) :
    av (fun x => f (x+t)) = av f := (Classical.choice (mean_exists G)).shift f hf t


lemma av_congr {f g : G → ℝ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)

lemma av_le {f : G → ℝ} {c : ℝ} (hf : Bd f) (h : ∀ x, f x ≤ c) : av f ≤ c :=
  (av_mono hf (Bd.const c) h).trans_eq (av_const _)

lemma le_av {f : G → ℝ} {c : ℝ} (hf : Bd f) (h : ∀ x, c ≤ f x) : c ≤ av f :=
  (av_const _).symm.le.trans (av_mono (Bd.const c) hf h)

lemma av_add (f g : G → ℝ) : av (fun x => f x + g x) = av f + av g :=
  map_add av f g

lemma av_sub (f g : G → ℝ) : av (fun x => f x - g x) = av f - av g :=
  map_sub av f g

lemma av_mul (a : ℝ) (f : G → ℝ) : av (fun x => a * f x) = a * av f :=
  map_smul av a f

lemma av_mul' (f : G → ℝ) (a : ℝ) : av (fun x => f x * a) = av f * a := by
  simp_rw [mul_comm _ a, av_mul]

lemma av_sum {ι : Type*} (s : Finset ι) (F : G → ι → ℝ) :
    av (fun x => ∑ i ∈ s, F x i) = ∑ i ∈ s, av (fun x => F x i) := by
  rw [← map_sum]
  apply av_congr
  intro x
  rw [sum_apply]

lemma Bd.av {α : Type} {f : α → G → ℝ} {B : ℝ} (h : ∀ x y, |f x y| ≤ B) :
    Bd (fun x => Near.av (f x)) := by
  refine ⟨B, fun x => abs_le.mpr ⟨le_av ⟨B,h x⟩ ?_,av_le ⟨B,h x⟩ ?_⟩⟩
  · exact fun y => (abs_le.mp (h _ y)).1
  · exact fun y => (abs_le.mp (h _ y)).2

end Astra963.Near
