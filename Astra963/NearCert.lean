module

public import Astra963.NearParts

/-! Rational certificates. Each line gives the interval endpoints and an
upper bound in millionths. For early lists the other number is the
integer root k. For the last list the other entries are the quadratic
coefficients and an integer minimizer. Every check uses Lean arithmetic. -/

@[expose] public section

noncomputable section
namespace Astra963.Near
open Finset

set_option maxHeartbeats 1400000

private lemma f1 : FirstCheck 0 1 1 766667 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f2 : FirstCheck 1 (141/100) 2 161721 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f3 : FirstCheck (141/100) (173/100) 3 89640 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f4 : FirstCheck (173/100) 2 4 58732 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f5 : FirstCheck 2 (223/100) 5 41031 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f6 : FirstCheck (223/100) (61/25) 6 31882 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f7 : FirstCheck (61/25) (66/25) 7 26369 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f8 : FirstCheck (66/25) (141/50) 8 20943 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f9 : FirstCheck (141/50) 3 9 18744 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f10 : FirstCheck 3 (79/25) 10 15044 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f11 : FirstCheck (79/25) (331/100) 11 12912 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f12 : FirstCheck (331/100) (173/50) 12 11902 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f13 : FirstCheck (173/50) (18/5) 13 10285 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f14 : FirstCheck (18/5) (187/50) 14 9579 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f15 : FirstCheck (187/50) (387/100) 15 8316 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

private lemma f16 : FirstCheck (387/100) 4 16 7816 := by
  norm_num [FirstCheck,firstA,firstB,integralQ]

theorem first_integral {S : Finset ℕ} {j H : ℕ} {s : ℝ}
    (hs : Setup j S) (hL : 2 ≤ width .early H)
    (hD : target .early S.card (width .early H) = s^2) (hs' : 4 ≤ s) :
    seg 0 (4/s) (mainCost .early S j H) ≤ (1292/1000)/s := by
  have h1 := first_part hs hL hD hs' f1
  have h2 := h1.join (first_part hs hL hD hs' f2)
  have h3 := h2.join (first_part hs hL hD hs' f3)
  have h4 := h3.join (first_part hs hL hD hs' f4)
  have h5 := h4.join (first_part hs hL hD hs' f5)
  have h6 := h5.join (first_part hs hL hD hs' f6)
  have h7 := h6.join (first_part hs hL hD hs' f7)
  have h8 := h7.join (first_part hs hL hD hs' f8)
  have h9 := h8.join (first_part hs hL hD hs' f9)
  have h10 := h9.join (first_part hs hL hD hs' f10)
  have h11 := h10.join (first_part hs hL hD hs' f11)
  have h12 := h11.join (first_part hs hL hD hs' f12)
  have h13 := h12.join (first_part hs hL hD hs' f13)
  have h14 := h13.join (first_part hs hL hD hs' f14)
  have h15 := h14.join (first_part hs hL hD hs' f15)
  have h16 := h15.join (first_part hs hL hD hs' f16)
  have hh := h16.bound
  rw [zero_div] at hh
  exact hh.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))

private lemma t1 : LastCheck 0 (1/10) (3/14) (-1) 3 3 271215 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t2 : LastCheck (1/10) (2/15) (5/42) (-19/21) 3 4 66600 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t3 : LastCheck (2/15) (7/30) (5/84) (-11/14) 3 7 107921 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t4 : LastCheck (7/30) (4/15) (3/56) (-3/4) 3 7 14068 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t5 : LastCheck (4/15) (3/10) (1/24) (-2/3) 3 8 11519 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t6 : LastCheck (3/10) (1/3) (3/110) (-6/11) 3 10 9426 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t7 : LastCheck (1/3) (11/30) (1/78) (-1/3) (7/3) 13 6070 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t8 : LastCheck (11/30) (2/5) (1/105) (-2/7) (16/7) 15 4996 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t9 : LastCheck (2/5) (13/30) (1/153) (-4/17) (38/17) 18 4203 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t10 : LastCheck (13/30) (7/15) (1/210) (-1/5) (11/5) 21 3595 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t11 : LastCheck (7/15) (1/2) (1/276) (-4/23) (50/23) 24 3094 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t12 : LastCheck (1/2) (8/15) (1/455) (-54/455) (108/65) 27 2074 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t13 : LastCheck (8/15) (17/30) (1/609) (-62/609) (992/609) 31 1819 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t14 : LastCheck (17/30) (3/5) (5/3696) (-85/924) (425/264) 34 1594 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t15 : LastCheck (3/5) (19/30) (5/4662) (-190/2331) (1235/777) 38 1413 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t16 : LastCheck (19/30) (2/3) (1/1148) (-3/41) (129/82) 42 1266 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t17 : LastCheck (2/3) (7/10) (1/1449) (-94/1449) (752/483) 47 1135 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t18 : LastCheck (7/10) (11/15) (1/2352) (-17/392) (221/196) 51 750 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t19 : LastCheck (11/15) (23/30) (1/2862) (-56/1431) (532/477) 56 678 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t20 : LastCheck (23/30) (4/5) (1/3422) (-61/1711) (1891/1711) 61 617 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t21 : LastCheck (4/5) (5/6) (1/4160) (-67/2080) (1139/1040) 67 565 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t22 : LastCheck (5/6) (13/15) (1/4830) (-24/805) (876/805) 72 517 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t23 : LastCheck (13/15) (9/10) (1/5700) (-13/475) (1027/950) 78 477 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t24 : LastCheck (9/10) (14/15) (1/6642) (-28/1107) (1190/1107) 84 441 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t25 : LastCheck (14/15) (29/30) (1/7656) (-15/638) (1365/1276) 90 409 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

private lemma t26 : LastCheck (29/30) 1 (1/8742) (-32/1457) (1552/1457) 96 380 := by
  norm_num [LastCheck,lastD,quad,trim,w,integralQ]

theorem last_integral {S : Finset ℕ} {j H : ℕ}
    (hs : Setup j S) (hL : 2 ≤ width .last H)
    (hD : target .last S.card (width .last H) = lastD) :
    area (mainCost .last S j H) ≤ 517/1000 := by
  have h1 := last_part hs hL hD t1
  have h2 := h1.join (last_part hs hL hD t2)
  have h3 := h2.join (last_part hs hL hD t3)
  have h4 := h3.join (last_part hs hL hD t4)
  have h5 := h4.join (last_part hs hL hD t5)
  have h6 := h5.join (last_part hs hL hD t6)
  have h7 := h6.join (last_part hs hL hD t7)
  have h8 := h7.join (last_part hs hL hD t8)
  have h9 := h8.join (last_part hs hL hD t9)
  have h10 := h9.join (last_part hs hL hD t10)
  have h11 := h10.join (last_part hs hL hD t11)
  have h12 := h11.join (last_part hs hL hD t12)
  have h13 := h12.join (last_part hs hL hD t13)
  have h14 := h13.join (last_part hs hL hD t14)
  have h15 := h14.join (last_part hs hL hD t15)
  have h16 := h15.join (last_part hs hL hD t16)
  have h17 := h16.join (last_part hs hL hD t17)
  have h18 := h17.join (last_part hs hL hD t18)
  have h19 := h18.join (last_part hs hL hD t19)
  have h20 := h19.join (last_part hs hL hD t20)
  have h21 := h20.join (last_part hs hL hD t21)
  have h22 := h21.join (last_part hs hL hD t22)
  have h23 := h22.join (last_part hs hL hD t23)
  have h24 := h23.join (last_part hs hL hD t24)
  have h25 := h24.join (last_part hs hL hD t25)
  have h26 := h25.join (last_part hs hL hD t26)
  have hh := h26.bound
  simp only [div_one,seg_full] at hh
  exact hh.trans (by norm_num)

end Astra963.Near
