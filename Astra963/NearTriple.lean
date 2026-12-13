module

public import Astra963.NearPrices

/-! Choosing the terminal triple. For distinct positive integer codes an
obstruction has the form a + b = c up to permutation. For fixed a the
graph of such obstructions contains no triangle. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

def Block (a b c : ℤ) := a+b=c ∨ a+c=b ∨ b+c=a

private lemma triangle {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    ¬Block a b c ∨ ¬Block a b d ∨ ¬Block a c d := by
  unfold Block
  omega

lemma triple_free {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) (hg : ¬ Block a b c) :
    Free ![a,b,c] := by
  intro e he hr
  simp [Fin.sum_univ_succ] at hr
  unfold Block at hg
  have hh : e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 := by
    rcases digit (he 0) with h|h|h <;> rcases digit (he 1) with k|k|k <;>
      rcases digit (he 2) with l|l|l <;> rw [h,k,l] at hr <;> omega
  funext i
  fin_cases i <;> simp [hh.1,hh.2.1,hh.2.2]

variable {α : Type} {F : ℝ → Finset α} {J : ℕ} {c : α → ℤ}

private lemma take_point (hf : Monotone F) (hj : 0 < J)
    (hp : ∀ x ∈ F 1, 0 < c x) (hi : Set.InjOn c ↑(F 1))
    (k : ℕ) (h : price F J k < 1) (A : Finset ℤ) (hn : A.card < k) :
    ∃ a ∈ F (price F J k), 0 < c a ∧ c a ∉ A := by
  let X := F (price F J k)
  have hs : X ⊆ F 1 := hf h.le
  have hin : Set.InjOn c ↑X := fun _ hx _ hy => hi (hs hx) (hs hy)
  have hc : A.card < (X.image c).card := by
    rw [card_image_of_injOn hin]
    exact hn.trans_le (price_enough hf hj h)
  have hh : ¬ X.image c ⊆ A := fun he => hc.not_ge (card_le_card he)
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  exact ⟨a,ha,hp a (hs ha),hv'⟩

private lemma take_five (hf : Monotone F) (hj : 0 < J)
    (hp : ∀ x ∈ F 1, 0 < c x) (hi : Set.InjOn c ↑(F 1)) (h5 : price F J 5 < 1) :
    ∃ a ∈ F (price F J 1), ∃ b ∈ F (price F J 2), ∃ d ∈ F (price F J 5),
      Free ![c a,c b,c d] := by
  have pick := take_point hf hj hp hi
  have hm := price_mono F J
  obtain ⟨a,ha,ha',_⟩ := pick 1 ((hm (by decide : 1 ≤ 5)).trans_lt h5) ∅ (by simp)
  obtain ⟨b,hb,hb',hba⟩ := pick 2 ((hm (by decide : 2 ≤ 5)).trans_lt h5) {c a} (by simp)
  obtain ⟨d,hd,hd',hdn⟩ := pick 5 h5 {c a,c b,c a+c b,|c a-c b|} (by
    have h := card_insert_le (c a) {c b,c a+c b,|c a-c b|}
    have h' := card_insert_le (c b) {c a+c b,|c a-c b|}
    have h'' := card_insert_le (c a+c b) {|c a-c b|}
    rw [card_singleton] at h''
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hba hdn
  refine ⟨a,ha,b,hb,d,hd,triple_free ha' hb' hd' hba hdn.1 hdn.2.1 ?_⟩
  unfold Block
  rcases le_total (c a) (c b) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdn
    omega
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdn
  omega

private lemma take_four (hf : Monotone F) (hj : 0 < J)
    (hp : ∀ x ∈ F 1, 0 < c x) (hi : Set.InjOn c ↑(F 1)) (h4 : price F J 4 < 1) :
    ∃ a ∈ F (price F J 1), ∃ b ∈ F (price F J 3), ∃ d ∈ F (price F J 4),
      Free ![c a,c b,c d] := by
  have pick := take_point hf hj hp hi
  have hm := price_mono F J
  have h3 := (hm (by decide : 3 ≤ 4)).trans_lt h4
  obtain ⟨a,ha,ha',_⟩ := pick 1 ((hm (by decide : 1 ≤ 4)).trans_lt h4) ∅ (by simp)
  obtain ⟨b,hb,hb',hba⟩ := pick 3 h3 {c a} (by simp)
  obtain ⟨d,hd,hd',hdn⟩ := pick 3 h3 {c a,c b} (by
    have h := card_insert_le (c a) {c b}
    rw [card_singleton] at h
    omega)
  obtain ⟨e,he,he',hen⟩ := pick 4 h4 {c a,c b,c d} (by
    have h := card_insert_le (c a) {c b,c d}
    have h' := card_insert_le (c b) {c d}
    rw [card_singleton] at h'
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hba hdn hen
  rcases triangle ha' hb' hd' he' hdn.2 hen.1 hen.2.1 hen.2.2 with h|h|h
  · exact ⟨a,ha,b,hb,d,hf (hm (by decide : 3 ≤ 4)) hd,triple_free ha' hb' hd' hba hdn.1 hdn.2 h⟩
  · exact ⟨a,ha,b,hb,e,he,triple_free ha' hb' he' hba hen.1 hen.2.1 h⟩
  exact ⟨a,ha,d,hd,e,he,triple_free ha' hd' he' hdn.1 hen.1 hen.2.2 h⟩

private lemma assemble_three {i k : ℕ} {f : ℝ}
    (ht : price F J 1 + price F J i + price F J k ≤ f)
    (ha : ∃ a ∈ F (price F J 1), ∃ b ∈ F (price F J i), ∃ d ∈ F (price F J k),
      Free ![c a,c b,c d]) :
    ∃ (p : Fin 3 → α) (h : Fin 3 → ℝ), (∀ i, 0 ≤ h i ∧ p i ∈ F (h i)) ∧
      Free (fun i => c (p i)) ∧ (∑ i, h i) ≤ f := by
  obtain ⟨a,ha,b,hb,d,hd,hc⟩ := ha
  refine ⟨![a,b,d],![price F J 1,price F J i,price F J k],?_,?_,?_⟩
  · intro u
    fin_cases u <;> simp [ha,hb,hd,price_nn]
  · convert hc using 1
    funext u
    fin_cases u <;> rfl
  simpa [Fin.sum_univ_succ,add_assoc] using ht

theorem three_from_mesh (hf : Monotone F) (hj : 0 < J)
    (hp : ∀ x ∈ F 1, 0 < c x) (hi : Set.InjOn c ↑(F 1))
    (hc : grid J (fun h => trim h (F h).card) < 1) :
    ∃ (p : Fin 3 → α) (h : Fin 3 → ℝ), (∀ i, 0 ≤ h i ∧ p i ∈ F (h i)) ∧
      Free (fun i => c (p i)) ∧ (∑ i, h i) ≤ grid J (fun h => trim h (F h).card) := by
  rcases terminal_prices hf hj hc with h|h
  · exact assemble_three h (take_five hf hj hp hi (by
      linarith [price_nn F J 1,price_nn F J 2]))
  exact assemble_three h (take_four hf hj hp hi (by
    linarith [price_nn F J 1,price_nn F J 3]))

end Astra963.Near
