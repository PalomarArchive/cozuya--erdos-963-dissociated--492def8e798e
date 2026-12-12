module

public import Astra963.Transfer

/-! Dyadic intervals, the top part of the input, and the recurrence. -/

@[expose] public section

open Finset
namespace Astra963

def Dyadic (S : Finset ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≤ 2*y

private theorem short_pair {w x y M : ℕ} (hM : 0 < M) (hx : M ≤ x) (hy : M ≤ y)
    (h : w*(x-M)/M = w*(y-M)/M) :
    (w:ℤ) * |(x:ℤ)-y| ≤ y := by
  have h1 := Nat.div_mul_le_self (w*(x-M)) M
  have h2 := Nat.div_mul_le_self (w*(y-M)) M
  have h3 := Nat.lt_mul_div_succ (w*(x-M)) hM
  have h4 := Nat.lt_mul_div_succ (w*(y-M)) hM
  rw [h] at h1 h3
  rw [mul_add, mul_one, mul_comm M] at h3 h4
  have he : (w:ℤ) * |(x:ℤ)-y| = |((w*(x-M):ℕ):ℤ) - ((w*(y-M):ℕ):ℤ)| := by
    rw [← abs_of_nonneg (Int.natCast_nonneg w), ← abs_mul]
    push_cast [Nat.cast_sub hx, Nat.cast_sub hy]
    ring_nf
  rw [he, abs_le]
  omega

theorem dyadic_slice (S : Finset ℕ) {w n : ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hs : Dyadic S) (hn : 0 < n) (hc : (w+1)*n ≤ S.card) :
    ∃ T ⊆ S, n ≤ T.card ∧ Narrow w T := by
  have hnS : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hc)
  let M := S.min' hnS
  have hm : M ∈ S := min'_mem S hnS
  have hM := hpos _ hm
  have hm' : ∀ x ∈ S, M ≤ x := fun x hx => min'_le _ x hx
  let f := fun x => w*(x-M)/M
  have hf : ∀ x ∈ S, f x ∈ range (w+1) := by
    intro x hx
    rw [mem_range, Nat.div_lt_iff_lt_mul hM]
    have h := hs _ hx _ hm
    rw [add_mul, one_mul]
    have hh : w*(x-M) ≤ w*M := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (n := n)
    hf (nonempty_range_iff.mpr (by omega)) (by simpa using hc)
  refine ⟨_, filter_subset _ _, hi, ?_⟩
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact short_pair hM (hm' _ hx) (hm' _ hy) (hx'.trans hy'.symm)

private theorem window_rank {r t q : ℕ} (ht : 0 < t) (hr : 0 < r) (hq : 0 < q)
    (c : Fin r → ℕ) (hl : ∀ i, c i < q) (hb : BalancedModular q c)
    (hts : (4*r+1)*r*(r+1) ≤ t*2^t)
    (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) (hs : Dyadic S)
    (hn : (4*t+1)*(32*(4*t)*((t+1)*q)*2^t) ≤ S.card) :
    Strong S (t+r) := by
  obtain ⟨T,hTS,hT,hT'⟩ := dyadic_slice S hpos hs (by positivity) hn
  have hL : (4*r+1)*(32*(4*r)*((t+1)*q)*(r+1)) ≤ T.card := by
    apply le_trans _ hT
    convert Nat.mul_le_mul_left (128*((t+1)*q)) hts using 1 <;> ring
  obtain ⟨U,hUT,hU,hU'⟩ := dyadic_slice T (fun x hx => hpos x (hTS hx))
    (fun x hx y hy => hs x (hTS hx) y (hTS hy)) (by positivity) hL
  exact strong_mono hTS (transfer ht hr hq c hl hb T U hUT
    (fun x hx => hpos x (hTS hx)) hT' hU' hT hU)

private theorem dyadic_top {u h : ℕ} (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hmax : ∀ x ∈ S, x ≤ u) (htop : ∀ x ∈ S, u < h*x)
    {N : ℕ} (hn : (Nat.log 2 h + 1)*N ≤ S.card) :
    ∃ T ⊆ S, N ≤ T.card ∧ Dyadic T := by
  let f := fun x => Nat.log 2 (u/x)
  have hf : ∀ x ∈ S, f x ∈ range (Nat.log 2 h + 1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((Nat.div_lt_iff_lt_mul (hpos _ hx)).mpr (htop _ hx)).le))
  obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (n := N)
    hf (nonempty_range_iff.mpr (by omega)) (by simpa using hn)
  refine ⟨_, filter_subset _ _, hi, ?_⟩
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hp : 0 < u/x := Nat.div_pos (hmax _ hx) (hpos _ hx)
  have hu : 2^f x * x ≤ u := (Nat.le_div_iff_mul_le (hpos _ hx)).mp
    (Nat.pow_log_le_self _ hp.ne')
  have hv : u < 2^(f y + 1) * y := (Nat.div_lt_iff_lt_mul (hpos _ hy)).mp
    (Nat.lt_pow_succ_log_self (by decide) _)
  rw [hx'] at hu
  rw [hy', pow_succ, mul_assoc] at hv
  exact Nat.le_of_mul_le_mul_left (hu.trans hv.le) (by positivity)


/-- The extra t labels are logarithmic in the requested rank. -/
private theorem room {k : ℕ} (hk : 6 ≤ k) : 12*(k+2) ≤ 2^(3*k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.mul_succ 3 k, pow_add]
    omega

private theorem slots {r t k : ℕ} (ht : t = 12*(k+2)) (hr : 0 < r)
    (hu : r ≤ 2^(3*(k+2))) :
    (4*r+1)*r*(r+1) ≤ t*2^t := by
  have hh : 0 < t := by omega
  calc
    _ ≤ (5*r)*r*(2*r) := by gcongr <;> omega
    _ ≤ 2^4 * r^3 := by nlinarith [show 0 ≤ r^3 by positivity]
    _ ≤ 2^4 * (2^(3*(k+2)))^3 := by gcongr
    _ ≤ 2^t := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ hh

private theorem scale_cost {t r k h q : ℕ} (ht : t = 12*(k+2))
    (hr : t+r = h) (hq : 2^k * q ≤ 2 * 2^r) (hL : Nat.log 2 h < 3*(k+2)) :
    2^k * ((Nat.log 2 h + 1) * ((4*t+1)*(32*(4*t)*((t+1)*q)*2^t)))
      ≤ 2^24 * (k+2)^4 * 2^h := by
  calc
    _ = (Nat.log 2 h + 1)*(4*t+1)*128*t*(t+1)*2^t*(2^k*q) := by ring
    _ ≤ (3*(k+2))*(49*(k+2))*128*(12*(k+2))*(13*(k+2))*2^t*(2*2^r) := by
      gcongr <;> omega
    _ = 5870592*(k+2)^4*2^h := by
      rw [← hr, pow_add]
      ring
    _ ≤ _ := by gcongr; norm_num

/-- If appending the largest value cannot reach rank h, the cost of removing
    all large labels is bounded by a fixed polynomial times 2^h / 2^k. -/
theorem top_bound (S : Finset ℕ) {u k h : ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hmax : ∀ x ∈ S, x ≤ u) (htop : ∀ x ∈ S, u < h*x)
    (hk : 6 ≤ k) (hl : 3*(k+1) ≤ Nat.log 2 h) (hu : Nat.log 2 h < 3*(k+2))
    (h0 : 0 < h) (hn : ¬Strong S h) :
    2^k * S.card ≤ 2^24 * (k+2)^4 * 2^h := by
  let t := 12*(k+2)
  let r := h - t
  have ht : 0 < t := by unfold t; positivity
  have hh := (Nat.le_log_iff_pow_le (by decide) h0.ne').mp hl
  have hh' : 2^(3*k)*2^3 ≤ h := by rwa [Nat.mul_succ, pow_add] at hh
  have hrt : t ≤ 2^(3*k) := room hk
  have hr : 0 < r := by unfold r; omega
  have he : t+r = h := by unfold r; omega
  have hq : 2 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k)
  have hk' : (2^k)^3 ≤ r := by rw [← pow_mul, mul_comm k 3]; omega
  obtain ⟨q,c,hq0,hq',hc,hb⟩ := good_of_cube hq hk'
  apply le_trans _ (scale_cost (t := t) rfl he hq' hu)
  apply Nat.mul_le_mul_left
  by_contra! h
  obtain ⟨T,hT,hN,hD⟩ := dyadic_top S hpos hmax htop h.le
  have hr' : r ≤ 2^(3*(k+2)) := by
    have hu' := (Nat.log_lt_iff_lt_pow (by decide) h0.ne').mp hu
    omega
  apply hn
  rw [← he]
  exact strong_mono hT (window_rank ht hr hq0 c hc hb (slots rfl hr hr') T
    (fun x hx => hpos x (hT hx)) hD hN)


private theorem slow {j k : ℕ} (hk : 52 ≤ k) (hj : j ≤ 2) :
    (k+j+2)^4 ≤ 2*(k+2)^4 := by
  have h := Nat.pow_le_pow_left (show 8*(k+j+2) ≤ 9*(k+2) by omega) 4
  rw [mul_pow, mul_pow] at h
  omega

def lower (m : ℕ) : ℕ := m+52+4*Nat.log 2 m

private theorem growth (m k : ℕ) (hk : lower m ≤ k) :
    2^(m+26)*(k+2)^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hm := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    rw [pow_succ] at hm
    have hj := Nat.lt_two_pow_self (n := Nat.log 2 m)
    have hu : lower m + 2 ≤ 2^6*2^Nat.log 2 m := by unfold lower; omega
    calc
      _ ≤ 2^(m+26)*(2^6*2^Nat.log 2 m)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ ≤ 2^lower m := by
        rw [← pow_add, ← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold lower
        omega
  | succ k hk ih =>
    have hh := Nat.mul_le_mul_left (2^(m+26)) (slow (j := 1) (k := k)
      (by unfold lower at hk; omega) (by decide))
    rw [pow_succ 2 k]
    change 2^(m+26)*(k+1+2)^4 ≤ _
    rw [mul_left_comm _ 2] at hh
    omega

def cut (m : ℕ) : ℕ := 2^(3*(lower m+1))

private theorem top_fraction (S : Finset ℕ) (m : ℕ) {h u : ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hmax : ∀ x ∈ S, x ≤ u) (htop : ∀ x ∈ S, u < h*x)
    (hh : cut m ≤ h) (hn : ¬Strong S h) : 2^(m+2) * S.card ≤ 2^h := by
  have hh0 : 0 < h := lt_of_lt_of_le (by unfold cut; positivity) hh
  have hl : 3*(lower m+1) ≤ Nat.log 2 h := (Nat.le_log_iff_pow_le (by decide) hh0.ne').mpr hh
  let k := Nat.log 2 h / 3 - 1
  have hk : lower m ≤ k := by unfold k; omega
  have hb := top_bound S hpos hmax htop (k := k) (by unfold lower at hk; omega) (by unfold k; omega)
    (by unfold k; omega) hh0 hn
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^24 * (k+2)^4 by positivity)
  calc
    _ = 2^(m+26)*(k+2)^4*S.card := by rw [pow_add 2 m 26, pow_add 2 m 2]; ring
    _ ≤ 2^k * S.card := Nat.mul_le_mul_right _ (growth m k hk)
    _ ≤ _ := hb

theorem recurrence (m h : ℕ) (hh : cut m ≤ h) (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hn : ¬Strong S h) :
    2^(m+1) * S.card ≤ 2^h + 2^(m+1) * 3^cut m := by
  induction h, hh using Nat.le_induction generalizing S with
  | base =>
    have hs : S.card ≤ 3^cut m := le_of_not_gt (fun he => hn (strong_crude S _ he))
    exact le_add_left (Nat.mul_le_mul_left _ hs)
  | succ h hh ih =>
    by_cases hne : S.Nonempty
    · let u := S.max' hne
      have hu : u ∈ S := S.max'_mem hne
      let T := S.filter (fun x => (h+1)*x ≤ u)
      let U := S.filter (fun x => ¬ (h+1)*x ≤ u)
      have ht : T ⊆ S := filter_subset _ _
      have hub : U ⊆ S := filter_subset _ _
      have hnT : ¬ Strong T h := fun he => hn (strong_large he ht hu (hpos u hu)
        (fun x hx => (mem_filter.mp hx).2))
      have hnU : ¬ Strong U (h+1) := fun he => hn (strong_mono hub he)
      have ht' := ih T (fun x hx => hpos _ (ht hx)) hnT
      have hu' := top_fraction U m (u := u) (fun x hx => hpos _ (hub hx))
        (fun x hx => S.le_max' _ (hub hx)) (fun x hx => lt_of_not_ge (mem_filter.mp hx).2)
        (by omega) hnU
      have hc : T.card + U.card = S.card := card_filter_add_card_filter_not _
      rw [← hc, mul_add, pow_succ 2 h]
      rw [show m+2 = (m+1)+1 by omega, pow_succ 2 (m+1), pow_succ 2 h,
        mul_right_comm] at hu'
      omega
    · simp [not_nonempty_iff_eq_empty.mp hne]

def level (m : ℕ) : ℕ := m+2 + 2*cut m

/-- Uniform improvement on log₂(card) by any prescribed additive constant. -/
theorem strong_positive (S : Finset ℕ) (h m : ℕ) (hh : level m ≤ h)
    (hpos : ∀ x ∈ S, 0 < x) (hsize : 2^h ≤ 2^m * S.card) : Strong S h := by
  by_contra hn
  unfold level at hh
  have hr := recurrence m h (by omega) S hpos hn
  have ht : 2^(m+1) * 3^cut m < 2^h := by
    calc
      _ ≤ 2^(m+1) * (2^2)^cut m := by gcongr; norm_num
      _ = 2^(m+1+2*cut m) := by rw [← pow_mul, ← pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [pow_succ 2 m] at ht
  rw [pow_succ 2 m, mul_right_comm] at hr
  omega

end Astra963
