module

public import Astra963.NearHits

/-! Conditional moments of a single second-phase hit. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

abbrev Plane := ℝ × ℝ

def phase (L : ℝ) (x : ℕ) (q : ℤ) (t : Plane) := (x*t.1 + q*t.2)/L

def B (o : Kind) (S : Finset ℕ) (L r : ℝ) (x : ℕ) (q : ℤ) (t : Plane) :=
  hit o S x q r (phase L x q t)

def level (A x : ℕ) (q : ℤ) := ∑ e ∈ A.divisors,
  if e ∣ x ∧ (e:ℤ) ∣ q then mu e / e else 0

variable {o : Kind} {S : Finset ℕ} {x y : ℕ} {q s : ℤ} {r L : ℝ}

lemma B_nn (o S L r x q t) : 0 ≤ B o S L r x q t := hit_nn ..

lemma B_one (o S L x q t) (hr : 0 ≤ r) (hu : 2*r ≤ 1) : B o S L r x q t ≤ 1 :=
  hit_one o S x q hr hu _

lemma Bd.B (o S L x q) (hr : 0 ≤ r) (hu : 2*r ≤ 1) :
    Bd (Near.B o S L r x q) := Bd.hit o S x q hr hu _

lemma av_mul_ind (o S x q) (hr : 0 ≤ r) {g : Plane → ℝ} (hg : Bd g)
    (h : ∀ a : ℝ, ∃ t : Plane, (∀ u, phase L x q (u+t) = phase L x q u + a) ∧
      ∀ u, g (u+t) = g u) :
    av (fun u => B o S L r x q u * g u) = 2*r*level (o.sieve S) x q * av g := by
  simp only [B,hit_expand o S x q hr,level,sum_mul,av_sum,mul_sum]
  apply sum_congr rfl
  intro e he
  have he' := Nat.pos_of_mem_divisors he
  by_cases hd : e ∣ x ∧ (e:ℤ) ∣ q
  · simp only [ite_eq_left hd,mul_assoc,av_mul]
    obtain ⟨t,ht,hg'⟩ := h (2*r)
    have hh := av_window (f:=fun u => shifted o e (phase L x q u)) (t:=t) (r/e) hg
      (fun u => ⟨0, by rw [ht,shifted,shifted]; push_cast; ring⟩) hg'
    rw [hh]
    ring
  simp [hd]

lemma av_B (o S q) (hL : 0 < L) (hx : 0 < x) (hr : 0 ≤ r) :
    av (B o S L r x q) = 2*r*level (o.sieve S) x q := by
  have ht (a : ℝ) : ∃ t : Plane, (∀ u, phase L x q (u+t) = phase L x q u + a) ∧
      ∀ u, (fun _ : Plane => (1:ℝ)) (u+t) = 1 := by
    refine ⟨(L*a/x,0),?_,fun _ => rfl⟩
    intro u
    simp only [phase,Prod.fst_add,Prod.snd_add,add_zero]
    field_simp
    ring
  simpa using av_mul_ind o S x q hr (Bd.const 1) ht

def parallel (x : ℕ) (q : ℤ) (y : ℕ) (s : ℤ) : Prop := (x:ℤ)*s = (y:ℤ)*q

instance (x q y s) : Decidable (parallel x q y s) := by unfold parallel; infer_instance

lemma av_BB_ind (o S) (hL : 0 < L) (hx : 0 < x) (hr : 0 ≤ r) (hu : 2*r ≤ 1)
    (hi : ¬ parallel x q y s) :
    av (fun t => B o S L r x q t * B o S L r y s t) =
      av (B o S L r x q) * av (B o S L r y s) := by
  have hn : (x:ℝ)*s - y*(q:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
  rw [av_B o S q hL hx hr]
  apply av_mul_ind o S x q hr (Bd.B o S L y s hr hu)
  intro a
  refine ⟨(a*L*s/(x*s-y*(q:ℝ)), -(a*L*y)/(x*s-y*(q:ℝ))),?_,?_⟩
  · intro u
    simp only [phase,Prod.fst_add,Prod.snd_add]
    field_simp
    ring
  intro u
  have he : phase L y s (u+(a*L*s/(x*s-y*(q:ℝ)), -(a*L*y)/(x*s-y*(q:ℝ)))) = phase L y s u := by
    simp only [phase,Prod.fst_add,Prod.snd_add]
    field_simp
    ring
  rw [B,B,he]

def raw (o : Kind) (L r : ℝ) (x : ℕ) (q : ℤ) (u : Plane) :=
  W r (phase L x q u - o.off/(o.step:ℝ))

lemma av_raw (o q r) (hL : 0 < L) (hx : 0 < x) : av (raw o L r x q) = 2*r := by
  apply av_W (t:=(L*(2*r)/x,0))
  intro u
  simp only [phase,Prod.fst_add,Prod.snd_add,add_zero]
  field_simp
  ring

lemma av_BB_grid (o S x q s) (hL : 0 < L) (hy : 0 < y)
    (hr : 0 ≤ r) (hu : 2*r ≤ 1) :
    av (fun u => B o S L r x q u * B o S L r y s u) ≤
      (2*r+1/(den x y:ℝ)) * (2*r) := by
  have hb : 0 < (den x y:ℝ) := by exact_mod_cast den_pos x hy
  have h₀ : ∀ x q, Bd (raw o L r x q) := fun _ _ => Bd.W hr _
  have hl (x q u) : B o S L r x q u ≤ raw o L r x q u := hit_le _ _ _ _ hr _
  apply (av_mono ((Bd.B o S L x q hr hu).mul (Bd.B o S L y s hr hu))
    ((h₀ x q).mul (h₀ y s)) (fun u => mul_le_mul (hl x q u) (hl y s u)
      (B_nn ..) (W_nn hr _))).trans
  conv_rhs => rhs; rw [← av_raw o s r hL hy]
  apply av_W_mul_le (f:=fun u => phase L x q u - o.off/(o.step:ℝ)) hb hr (h₀ y s)
    (fun _ => W_nn hr _)
  intro k
  obtain ⟨t,⟨j,hj⟩,⟨i,hi⟩⟩ := phase_step x hy k
  refine ⟨(L*t,0),fun u => ⟨j,?_⟩,?_⟩
  · have he : phase L x q (u+(L*t,0)) = phase L x q u + x*t := by
      simp only [phase,Prod.fst_add,Prod.snd_add,add_zero]
      field_simp
      ring
    rw [he,hj]
    ring
  intro u
  have he : phase L y s (u+(L*t,0)) - o.off/(o.step:ℝ) =
      (phase L y s u - o.off/(o.step:ℝ)) + i := by
    rw [← hi]
    simp only [phase,Prod.fst_add,Prod.snd_add,add_zero]
    field_simp
    ring
  exact (congrArg (W r) he).trans (W_shift _ _ _)

end Astra963.Near
