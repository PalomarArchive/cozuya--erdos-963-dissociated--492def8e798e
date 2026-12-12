module

public import Astra963.Averages

/-! Finite walks used for the explicit modular estimate. -/

@[expose] public section

namespace Astra963.Sweep

def Line : ℕ → List ℕ → ℕ → Prop
  | i,[],b => i = b
  | i,j::w,b => (i+1=j ∨ j+1=i) ∧ Line j w b

lemma line_join {a b c : ℕ} {w v : List ℕ} (hw : Line a w b) (hv : Line b v c) :
    Line a (w++v) c := by
  induction w generalizing a with
  | nil =>
    have h : a=b := hw
    exact h.symm ▸ hv
  | cons i w ih => exact ⟨hw.1,ih hw.2⟩

lemma line_walk {a : ℕ} {w : List ℕ} (hw : Line a w 0) : Walk (a::w) := by
  induction w generalizing a with
  | nil => exact ⟨hw,trivial⟩
  | cons i w ih => exact ⟨hw.1,ih hw.2⟩

def updown (a : ℕ) : ℕ → List ℕ
  | 0 => [a+1,a]
  | n+1 => (a+1)::(updown (a+1) n ++ [a])

lemma updown_path (a n : ℕ) : Line a (updown a n) a := by
  induction n generalizing a with
  | zero => exact ⟨Or.inl rfl,Or.inr rfl,rfl⟩
  | succ n ih =>
    rw [updown]
    exact ⟨Or.inl rfl, line_join (ih (a+1)) ⟨Or.inr rfl,rfl⟩⟩

lemma updown_length (a n : ℕ) : (updown a n).length = 2*(n+1) := by
  induction n generalizing a with
  | zero => simp [updown]
  | succ n ih => simp [updown,ih]; omega

lemma updown_mem (a n i : ℕ) : i ∈ updown a n ↔ a ≤ i ∧ i < a+n+2 := by
  induction n generalizing a with
  | zero => simp [updown];omega
  | succ n ih => simp [updown,ih];omega

def passes (L : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => passes L n ++ updown 0 (L-2)

lemma passes_path (L n : ℕ) : Line 0 (passes L n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact line_join ih (updown_path _ _)

lemma passes_length {L : ℕ} (h : 2 ≤ L) (n : ℕ) :
    (passes L n).length = 2*(L-1)*n := by
  induction n with
  | zero => simp [passes]
  | succ n ih =>
    rw [passes,List.length_append,updown_length,ih,show L-2+1=L-1 by omega]
    ring

def circuit : ℕ → List ℕ
  | 0 => []
  | n+1 => circuit n ++ passes (n+2) (n+4)

lemma circuit_path (n : ℕ) : Walk (0::circuit n) := by
  apply line_walk
  induction n with
  | zero => rfl
  | succ n ih => exact line_join ih (passes_path _ _)

lemma circuit_length (n : ℕ) : (0::circuit n).length ≤ (n+2)^3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.length_cons,circuit,List.length_append,passes_length (by omega),
      show n+2-1=n+1 by omega]
    rw [List.length_cons] at ih
    nlinarith

end Astra963.Sweep
