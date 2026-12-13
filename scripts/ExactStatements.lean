module

import Verification

open Filter Asymptotics Finset
open Astra963 (f gain level)
open Astra963.Rec (saving overhead)

-- These signatures are frozen independently of the proof declarations.
example : ∀ {V : Type*} [AddCommGroup V] [Module ℚ V] (m : ℕ) (S : Finset V)
    (_hh : level (m+1) ≤ Nat.log 2 S.card + m),
    ∃ T ⊆ S, T.card = Nat.log 2 S.card + m ∧ AddDissociated (T : Set V) :=
  @Astra963.large

example : ∀ (m : ℕ),
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ, S.card = n →
      ∃ T ⊆ S, T.card = Nat.log 2 n + m ∧ AddDissociated (T : Set ℝ) :=
  @Astra963.erdos963_plus

example :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ, S.card = n →
      ∃ T ⊆ S, T.card = Nat.log 2 n ∧ AddDissociated (T : Set ℝ) :=
  @Astra963.erdos963_eventually

example : ∀ (S : Finset ℝ) (_h : 2^164 ≤ Nat.log 2 S.card),
    ∃ T ⊆ S, T.card = Nat.log 2 S.card + gain S.card ∧ AddDissociated (T : Set ℝ) :=
  @Astra963.erdos963_rate

example : ∀ (n : ℕ),
    2^(2*f n) ≤ 3 * (f n * n^2) + 1 :=
  @Astra963.f_variance

example : ∀ {n : ℕ} (_hn : 2 ≤ n),
    2*f n ≤ 2*Nat.log 2 n + Nat.log 2 (Nat.log 2 n) + 8 :=
  @Astra963.f_upper

example : ∀ {n : ℕ} (_h : 2^164 ≤ Nat.log 2 n),
    Nat.log 2 n + gain n ≤ f n :=
  @Astra963.f_lower

example : ∀ (n : ℕ),
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 n ∧ Real.logb 2 n < (Nat.log 2 n : ℝ) + 1 :=
  @Astra963.log_int_bounds

example : ∀ {n : ℕ} (_h : 2^164 ≤ Nat.log 2 n),
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    L + J/3 - 4 * Real.logb 2 J - 60 ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ L + J/2 + 4 :=
  @Astra963.f_bounds

example :
    Tendsto (fun n : ℕ => (f n : ℝ) - Real.logb 2 n) atTop atTop :=
  @Astra963.erdos963_difference

example : ∀ (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ n : ℕ in atTop, let L := Real.logb 2 n
                        let J := Real.logb 2 L
                        L + (1/3-ε)*J ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ L + (1/2+ε)*J :=
  @Astra963.erdos963_second

example :
    (fun n : ℕ => (f n:ℝ)) ~[atTop] (fun n : ℕ => Real.logb 2 n) :=
  @Astra963.erdos963_asymptotic

example : ∀ (n d : ℕ),
    let h := f n + 1
    2^saving d h * n ≤ 2 * overhead d h * 2^h :=
  @Astra963.erdos963_recursive

example : ∀ {n : ℕ} (_h : 256 ≤ Nat.log 2 n),
    let l := Nat.log 2 n
    let j := Nat.log 2 l
    let a := Nat.log 2 j
    3*l + j ≤ 3*f n + 3*a + 300 ∧
    3*l + j ≤ 3*f n + 2*a + 3*Nat.log 2 a + 368 :=
  @Astra963.f_iterated_nat

example : ∀ {n : ℕ} (_h : 256 ≤ Nat.log 2 n),
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    let K := Real.logb 2 J
    L + J/3 - K - 102 ≤ (f n:ℝ) ∧
    L + J/3 - 2*K/3 - Real.logb 2 K - 125 ≤ (f n:ℝ) :=
  @Astra963.f_iterated

example : Erdos963.f = Astra963.f :=
  @Verification.f_eq

example :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n ≤ Erdos963.f n :=
  @Verification.erdos963_eventually

example : ∀ (m : ℕ),
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n + m ≤ Erdos963.f n :=
  @Verification.erdos963_plus

example : ∀ {n : ℕ} (_hn : 2^164 ≤ Nat.log 2 n),
    let L := Real.logb 2 n
    let J := Real.logb 2 L
    L + J / 3 - 4 * Real.logb 2 J - 60 ≤ (Erdos963.f n : ℝ) ∧
      (Erdos963.f n : ℝ) ≤ L + J / 2 + 4 :=
  @Verification.f_bounds

example :
    Tendsto (fun n : ℕ => (Erdos963.f n : ℝ) - Real.logb 2 n) atTop atTop :=
  @Verification.erdos963_difference

example : ∀ (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ n : ℕ in atTop,
      let L := Real.logb 2 n
      let J := Real.logb 2 L
      L + (1 / 3 - ε) * J ≤ (Erdos963.f n : ℝ) ∧
        (Erdos963.f n : ℝ) ≤ L + (1 / 2 + ε) * J :=
  @Verification.erdos963_second

example :
    (fun n : ℕ => (Erdos963.f n : ℝ)) ~[atTop] (fun n : ℕ => Real.logb 2 n) :=
  @Verification.erdos963_asymptotic

example : ∀ {n : ℕ} (_hn : 2^163 + 3 ≤ Nat.log 2 n),
    Nat.log 2 n ≤ Erdos963.f n :=
  @Verification.erdos963_floor

example : ∀ {n k : ℕ} (_hk : 2^163 + 3 ≤ k) (_hn : 2^k ≤ n),
    Nat.log 2 n ≤ Erdos963.f n :=
  @Verification.erdos963_floor_of_pow

example : ∀ (d : ℕ) (S : Finset ℕ), (∀ x ∈ S, 0 < x) →
    8 * 2^d ≤ S.card → Astra963.Strong S (d + 1) :=
  @Astra963.strong_eight

example : ∀ {V : Type*} [AddCommGroup V] [Module ℚ V] (S : Finset V),
    ∃ T ⊆ S, T.card = Nat.log 2 S.card - 3 ∧ AddDissociated (T : Set V) :=
  @Astra963.three_in_space

example : ∀ S : Finset ℝ,
    ∃ T ⊆ S, T.card = Nat.log 2 S.card - 3 ∧ AddDissociated (T : Set ℝ) :=
  @Astra963.erdos963_three_witness

example : ∀ n : ℕ, Nat.log 2 n ≤ Astra963.f n + 3 :=
  @Astra963.erdos963_three

example : ∀ n : ℕ, Nat.log 2 n ≤ Erdos963.f n + 3 :=
  @Verification.erdos963_three

example : ∀ (d : ℕ) (S : Finset ℝ), (∀ x ∈ S, 0 < x) → 8 * 2^d ≤ S.card →
    ∃ T ⊆ S, T.card = d + 1 ∧ AddDissociated (T : Set ℝ) :=
  @Astra963.erdos963_positive

example (S : Finset ℝ) : ∃ T ⊆ S, ⌊Real.logb 2 S.card⌋₊ ≤ T.card + 3 ∧
    ∀ A B : Finset ℝ, A ⊆ T → B ⊆ T → (∑ a ∈ A, a) = (∑ b ∈ B, b) → A = B := by
  obtain ⟨T,hT,hc,hd⟩ := Astra963.erdos963_three_witness S
  refine ⟨T,hT,?_,fun A B hA hB hab => hd hA hB hab⟩
  rw [show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, Real.natFloor_logb_natCast]
  omega

example (S : Finset ℝ) (h : S.card = 512) :
    ∃ T ⊆ S, T.card = 6 ∧ AddDissociated (T : Set ℝ) := by
  have hw := Astra963.erdos963_three_witness S
  rw [h, show Nat.log 2 512 - 3 = 6 by decide] at hw
  exact hw

example (n : ℕ) : ⌊Real.logb 2 n⌋₊ ≤ Astra963.f n + 3 := by
  rw [show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, Real.natFloor_logb_natCast]
  exact Astra963.erdos963_three n

example (P : Finset ℝ) (h : ∀ p ∈ P, 0 < p) (d : ℕ)
    (hd : ∀ T ⊆ P, AddDissociated (T : Set ℝ) → T.card ≤ d) :
    P.card < 8 * 2^d := by
  by_contra! hcard
  obtain ⟨T,hT,hc,ht⟩ := Astra963.erdos963_positive d P h hcard
  have := hd T hT ht
  omega

run_cmd Lean.logInfo "EXACT_STATEMENTS=PASS"
