module

public import Astra963.NearAffine

/-! A short disjunction proof for eight ordered points. Each clash
is an equality of the two outer gaps of a four-point subsequence. -/

@[expose] public section

namespace Astra963.Near
open Finset

set_option maxHeartbeats 9000000 in
private lemma ordered_eight (a b c d e f g h : ℤ)
    (h₁ : a < b) (h₂ : b < c) (h₃ : c < d) (h₄ : d < e)
    (h₅ : e < f) (h₆ : f < g) (h₇ : g < h)
    (h01234 : Clash a b c d e)
    (h01235 : Clash a b c d f)
    (h01236 : Clash a b c d g)
    (h01237 : Clash a b c d h)
    (h01245 : Clash a b c e f)
    (h01246 : Clash a b c e g)
    (h01247 : Clash a b c e h)
    (h01345 : Clash a b d e f)
    (h01346 : Clash a b d e g)
    (h01356 : Clash a b d f g)
    (h01357 : Clash a b d f h)
    (h02345 : Clash a c d e f)
    (h02346 : Clash a c d e g)
    (h02456 : Clash a c e f g)
    (h02567 : Clash a c f g h)
    (h03567 : Clash a d f g h)
    (h12356 : Clash b c d f g)
    (h12357 : Clash b c d f h)
    : False := by
  rcases h01234 with r2|r2|r2|r2|r2
  · rcases h01245 with r4|r4|r4|r4|r4
    · omega
    · omega
    · rcases h01246 with r6|r6|r6|r6|r6
      · omega
      · omega
      · omega
      · rcases h01247 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h01247 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · rcases h01357 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · omega
    · rcases h01246 with r6|r6|r6|r6|r6
      · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h01246 with r6|r6|r6|r6|r6
      · omega
      · omega
      · rcases h02456 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h01247 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega
  · rcases h01235 with r4|r4|r4|r4|r4
    · omega
    · omega
    · rcases h01236 with r6|r6|r6|r6|r6
      · omega
      · omega
      · omega
      · rcases h01237 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h02346 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
    · rcases h01236 with r6|r6|r6|r6|r6
      · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h02345 with r6|r6|r6|r6|r6
      · omega
      · omega
      · omega
      · omega
      · rcases h01236 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · rcases h01237 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · omega
  · rcases h01235 with r4|r4|r4|r4|r4
    · rcases h01245 with r6|r6|r6|r6|r6
      · omega
      · omega
      · rcases h01246 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · rcases h01247 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · rcases h01247 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · rcases h01357 with r12|r12|r12|r12|r12
            · omega
            · omega
            · omega
            · omega
            · omega
          · omega
      · rcases h01246 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h01246 with r8|r8|r8|r8|r8
        · omega
        · omega
        · rcases h01356 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · rcases h01247 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · omega
    · omega
    · omega
    · rcases h01236 with r6|r6|r6|r6|r6
      · rcases h01246 with r8|r8|r8|r8|r8
        · omega
        · omega
        · rcases h01356 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · rcases h01247 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h01245 with r6|r6|r6|r6|r6
      · omega
      · omega
      · rcases h02345 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · rcases h01246 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · rcases h01247 with r12|r12|r12|r12|r12
            · omega
            · omega
            · omega
            · omega
            · omega
          · rcases h02456 with r12|r12|r12|r12|r12
            · omega
            · omega
            · omega
            · omega
            · omega
      · omega
      · omega
  · rcases h01235 with r4|r4|r4|r4|r4
    · rcases h01245 with r6|r6|r6|r6|r6
      · omega
      · omega
      · rcases h01246 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · rcases h01247 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · rcases h01346 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
      · rcases h01246 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h01345 with r8|r8|r8|r8|r8
        · omega
        · omega
        · rcases h01246 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · rcases h01247 with r12|r12|r12|r12|r12
            · omega
            · omega
            · omega
            · omega
            · omega
          · omega
        · omega
        · omega
    · omega
    · omega
    · omega
    · omega
  · rcases h12356 with r4|r4|r4|r4|r4
    · omega
    · omega
    · rcases h02456 with r6|r6|r6|r6|r6
      · rcases h01235 with r8|r8|r8|r8|r8
        · rcases h01246 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h01236 with r8|r8|r8|r8|r8
        · rcases h01247 with r10|r10|r10|r10|r10
          · omega
          · omega
          · omega
          · omega
          · omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
    · rcases h12357 with r6|r6|r6|r6|r6
      · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h12357 with r6|r6|r6|r6|r6
      · omega
      · omega
      · rcases h02567 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h03567 with r8|r8|r8|r8|r8
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega

theorem aff_eight (S : Finset ℤ) (hs : 8 ≤ S.card) : HasAff S 5 := by
  by_contra hn
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq hs
  let f := T.orderEmbOfFin hT
  have hf (i : Fin 8) : f i ∈ S := ht (T.orderEmbOfFin_mem hT i)
  have hm : StrictMono f := f.strictMono
  apply ordered_eight (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) <;>
    first | exact hm (by decide)
          | exact clash S hn (hf _) (hf _) (hf _) (hf _) (hf _)
              (hm (by decide)) (hm (by decide)) (hm (by decide)) (hm (by decide))

end Astra963.Near
