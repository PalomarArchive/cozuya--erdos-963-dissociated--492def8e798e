module

public import Astra963.Base

/-! Peeling off an integer carry from the scaled average in the first slot.
Slot numbers start at 0. A list is applied from left to right. -/

@[expose] public section

namespace Astra963.Sweep
open Finset

def touches (i : ℕ) : List ℕ → Prop
  | [] => i = 0
  | j :: _ => i+1 = j ∨ j+1 = i

def Walk : List ℕ → Prop
  | [] => True
  | i :: w => touches i w ∧ Walk w

def unitZ : ℕ → ℤ := fun j => if j = 0 then 1 else 0

def pulse (i : ℕ) : ℕ → ℤ := fun j => if j = i ∨ j = i+1 then 1 else 0

def twice (i : ℕ) (u : ℕ → ℤ) : ℕ → ℤ :=
  fun j => if j = i ∨ j = i+1 then u i + u (i+1) else 2*u j

def out : List ℕ → (ℕ → ℤ) → ℤ
  | [],u => u 0
  | i :: w,u => out w (twice i u)

def weight : (w : List ℕ) → Fin w.length → ℤ
  | [] => Fin.elim0
  | i :: w => Fin.cons (out w (pulse i)) (fun j => 2*weight w j)

theorem out_lin (w : List ℕ) (u v : ℕ → ℤ) (a b : ℤ) :
    out w (fun j => a*u j + b*v j) = a*out w u + b*out w v := by
  induction w generalizing u v with
  | nil => rfl
  | cons i w ih =>
    have h : twice i (fun j => a*u j+b*v j) =
        fun j => a*twice i u j + b*twice i v j := by
      funext j
      unfold twice
      split <;> ring
    simp only [out,h,ih]

theorem out_mul (w : List ℕ) (a : ℤ) (u : ℕ → ℤ) :
    out w (fun j => a*u j) = a*out w u := by
  simpa using out_lin w u u a 0

theorem out_split (w : List ℕ) (i : ℕ) (u : ℕ → ℤ) :
    ∃ z : ℤ, out (i :: w) u = (u i + u (i+1)) * out w (pulse i) + 2*z := by
  let v := fun j => if j = i ∨ j = i+1 then 0 else u j
  refine ⟨out w v, ?_⟩
  rw [← out_lin, out]
  congr 1
  funext j
  dsimp [v,twice,pulse]
  split <;> simp

theorem out_odd (w : List ℕ) (i : ℕ) (hw : Walk w) (hi : touches i w) :
    ∃ t : ℤ, out w (pulse i) = 2*t+1 := by
  induction w generalizing i with
  | nil =>
    simp only [touches] at hi
    exact ⟨0,by simp [out,pulse,hi]⟩
  | cons j w ih =>
    obtain ⟨t,ht⟩ := ih j hw.2 hw.1
    obtain ⟨z,hz⟩ := out_split w j (pulse i)
    have hp : pulse i j + pulse i (j+1) = 1 := by
      simp only [touches] at hi
      unfold pulse
      split_ifs <;> omega
    rw [hp,one_mul,ht] at hz
    exact ⟨t+z,by omega⟩

def advance (i : ℕ) (u : ℕ → ℤ) (a : ℤ) : ℕ → ℤ :=
  fun j => if j = i ∨ j = i+1 then a else u j

theorem out_advance (w : List ℕ) (i : ℕ) (u : ℕ → ℤ) (a e : ℤ)
    (ha : u i + u (i+1) + e = 2*a) :
    out (i :: w) u + e*out w (pulse i) = 2*out w (advance i u a) := by
  have h : (fun j => (1:ℤ)*twice i u j + e*pulse i j) =
      fun j => 2*advance i u a j := by
    funext j
    simp only [twice,one_mul,pulse,advance]
    split <;> simp [ha]
  have hv := congrArg (out w) h
  rw [out_lin,out_mul,one_mul] at hv
  exact hv

theorem combine (w : List ℕ) (i : ℕ) (e : Fin (i::w).length → ℤ) :
    ∑ j, e j * weight (i::w) j =
      e 0 * out w (pulse i) + 2*∑ j, e j.succ * weight w j := by
  change (∑ j : Fin (w.length+1), e j * (Fin.cons (out w (pulse i))
    (fun k => 2*weight w k) : Fin (w.length+1) → ℤ) j) = _
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_left_comm (2:ℤ)]

theorem peel {w : List ℕ} {i : ℕ} (hw : Walk (i::w)) (u : ℕ → ℤ)
    (e : Fin (i::w).length → ℤ)
    (hz : out (i::w) u + ∑ j, e j * weight (i::w) j = 0) :
    ∃ a : ℤ, u i + u (i+1) + e 0 = 2*a ∧
      out w (advance i u a) + ∑ j, e j.succ * weight w j = 0 := by
  rw [combine] at hz
  obtain ⟨z,hs⟩ := out_split w i u
  obtain ⟨t,ht⟩ := out_odd w i hw.2 hw.1
  let y := u i + u (i+1) + e 0
  have hy : 2 ∣ y := by
    refine ⟨-(z + (∑ j, e j.succ * weight w j) + t*y), ?_⟩
    unfold y
    rw [hs,ht] at hz
    linear_combination hz
  obtain ⟨a,ha⟩ := hy
  refine ⟨a,ha, ?_⟩
  have hd := out_advance w i u a (e 0) ha
  omega

end Astra963.Sweep
