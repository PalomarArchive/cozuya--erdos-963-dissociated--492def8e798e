module

public import Astra963.Scales

/-! Either the upper labels contain a dense narrow cluster, or one can
use separated pools. The latter work for all choices of representatives. -/

@[expose] public section

namespace Astra963
open Finset

theorem ordered_parts (S : Finset ℕ) {a b : ℕ} (hn : a+b ≤ S.card) :
    ∃ T ⊆ S, ∃ U ⊆ S, a ≤ T.card ∧ b ≤ U.card ∧ ∀ x ∈ T, ∀ y ∈ U, x ≤ y := by
  let f := S.orderEmbOfFin rfl
  let u := fun i : Fin a => f ⟨i.val,by omega⟩
  let v := fun i : Fin b => f ⟨a + i.val,by omega⟩
  have hu : Function.Injective u := by
    intro i j he
    exact Fin.ext (congrArg (@Fin.val S.card) (f.injective he))
  have hv : Function.Injective v := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val S.card) (f.injective he)))
  refine ⟨univ.image u,?_,univ.image v,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact orderEmbOfFin_mem S _ _
  · intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact orderEmbOfFin_mem S _ _
  · simp [card_image_of_injective _ hu]
  · simp [card_image_of_injective _ hv]
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    apply f.monotone
    change i.val ≤ a + j.val
    omega

/-- Pools spaced by a factor exceeding two give signed independence. -/
private theorem spaced (S : Finset ℕ) {h w : ℕ} (hw : 0 < w)
    (hpos : ∀ x ∈ S, 0 < x) (hn : 2*h*w ≤ S.card)
    (hs : ∀ T ⊆ S, w ≤ T.card → ¬Dyadic T) :
    ∃ T : Fin h → Finset ℕ, (∀ i, T i ⊆ S) ∧ (∀ i, w ≤ (T i).card) ∧
    ∀ a : Fin h → ℕ, (∀ i, a i ∈ T i) →
      SignedDistinct a ∧ (∀ Y : ℕ, 0 < Y → (∀ x ∈ S, 2*x < Y) →
       ∀ e : Fin h → ℤ, (∀ i, |e i| ≤ 1) → |∑ i, e i * (a i:ℤ)| < (Y:ℤ)) := by
  induction h generalizing S with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun a _ =>
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun Y hY _ _ _ => ?_⟩⟩
    simpa using hY
  | succ h ih =>
    have hab : 2*h*w + w + w ≤ S.card := by
      rw [show 2*(h+1)*w = 2*h*w+w+w by ring] at hn
      exact hn
    obtain ⟨A,hA,B,hB,hA',hB',hle⟩ := ordered_parts S hab
    let y := B.min' (card_pos.mp (lt_of_lt_of_le hw hB'))
    have hy : y ∈ B := B.min'_mem _
    have hy' := hpos y (hB hy)
    let A' := A.filter (fun x => 2*x < y)
    have hA'' : A' ⊆ S := (filter_subset _ _).trans hA
    have hsize : 2*h*w ≤ A'.card := by
      have hc := card_filter_add_card_filter_not (s:=A) (fun x => 2*x < y)
      by_contra! hn'
      apply hs _ ((filter_subset (fun x => ¬ 2*x < y) A).trans hA) (by unfold A' at hn'; omega)
      intro x hx z hz
      exact (hle x (mem_filter.mp hx).1 y hy).trans (le_of_not_gt (mem_filter.mp hz).2)
    obtain ⟨T,hT,hsize',hrep⟩ := ih A' (fun x hx => hpos x (hA'' hx)) hsize
      (fun D hD => hs D (hD.trans hA''))
    refine ⟨Fin.cons B T,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hB
      | succ i => simpa using (hT i).trans hA''
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hB'
      | succ i => simpa using hsize' i
    intro a ha
    have h₀ : a 0 ∈ B := by simpa using ha 0
    have h₁ : y ≤ a 0 := min'_le _ _ h₀
    have ht : ∀ i : Fin h, a i.succ ∈ T i := fun i => by simpa using ha i.succ
    obtain ⟨hr,hl⟩ := hrep _ ht
    have htail := hl y hy' (fun x hx => (mem_filter.mp hx).2)
    constructor
    · have he : a = Fin.cons (a 0) (fun i : Fin h => a i.succ) := by
        ext i
        cases i using Fin.cases <;> simp
      rw [he]
      exact signed_cons hr (a 0) (fun e he' => ne_of_lt
        (lt_of_lt_of_le (htail e he') (by exact_mod_cast h₁)))
    · intro Y hY hYS e he
      have h₂ := hYS _ (hB h₀)
      rw [Fin.sum_univ_succ]
      have hv : |e 0 * (a 0:ℤ)| ≤ (a 0:ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        simpa using mul_le_mul_of_nonneg_right (he 0) (Int.natCast_nonneg (a 0))
      exact (abs_add_le _ _).trans_lt
        ((add_lt_add_of_le_of_lt hv (htail (fun i => e i.succ) (fun i => he _))).trans_le
          (by omega))


/-- The dense alternative needs to be narrow only at the upper end. -/
theorem pool_choice (S : Finset ℕ) {h r M N : ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hN : 0 < N) (hc : M + 2*h*((4*r+1)*N) ≤ S.card) :
    (∃ U ⊆ S, ∃ V ⊆ S, M ≤ U.card ∧ N ≤ V.card ∧
      (∀ x ∈ U, ∀ y ∈ V, x ≤ y) ∧ Narrow (4*r) V) ∨
    (∃ T : Fin h → Finset ℕ, (∀ i, T i ⊆ S) ∧ (∀ i, N ≤ (T i).card) ∧
      ∀ a : Fin h → ℕ, (∀ i, a i ∈ T i) → SignedDistinct a) := by
  obtain ⟨U,hU,V,hV,hU',hV',hle⟩ := ordered_parts S hc
  by_cases hz : ∃ D ⊆ V, (4*r+1)*N ≤ D.card ∧ Dyadic D
  · obtain ⟨D,hD,hD',hd⟩ := hz
    obtain ⟨W,hW,hw,hw'⟩ := dyadic_slice D (fun x hx => hpos x (hV (hD hx))) hd hN hD'
    exact Or.inl ⟨U,hU,W,hW.trans (hD.trans hV),hU',hw,
      fun x hx y hy => hle x hx y (hD (hW hy)),hw'⟩
  have hn : ∀ D ⊆ V, (4*r+1)*N ≤ D.card → ¬ Dyadic D :=
    fun D hD hD' hd => hz ⟨D,hD,hD',hd⟩
  obtain ⟨T,hT,hT',ha⟩ := spaced V (by positivity) (fun x hx => hpos x (hV hx)) hV' hn
  exact Or.inr ⟨T,fun i => (hT i).trans hV, fun i =>
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (hT' i), fun a hx => (ha a hx).1⟩

end Astra963
