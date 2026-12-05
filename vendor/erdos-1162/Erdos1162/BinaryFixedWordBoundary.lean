module

public import Erdos1162.BinaryChosenLocalClassification
public import Erdos1162.SmallDegreeTwoGroupNormalGeneration
public import Erdos1162.BinaryDegreeSixtyFourReduction

/-!
# Fixed-word bound from the remaining degree bounds

Reduces the canonical binary fixed-word bound `CanonicalBinaryFixedWordBound C A`, for an explicit
exponent `A` built from `surjCountExponent C`, to the excess classification at degree `32`, the
Normal-F quotient log bounds at degrees `16` and `32`, and the two degree-32 normal-width bounds
`BinaryDegreeThirtyTwoNormalWidth 9 7` and `BinaryDegreeThirtyTwoNormalWidth 10 6`
(`canonical_binary_fixed_word_of_remaining_degree_bounds`). The degree-64 normal generation bound
needed along the way comes from the two width bounds.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

open BinaryChosenLocalClassification BinaryNormalF BinaryPositiveEpimorphism

/-- The fixed-list count reduces to the degree-32 excess profile, the
Normal-F profiles at degrees 16 and 32, and the two high normal-rank
widths at degree 32. -/
theorem canonical_binary_fixed_word_of_remaining_degree_bounds (C : ℕ)
    (h32 : ExcessClassificationAtDegree 32)
    (hF16 : QuotientLogBoundAtDegree 16) (hF32 : QuotientLogBoundAtDegree 32)
    (hNine : BinaryDegreeThirtyTwoNormalWidth 9 7)
    (hTen : BinaryDegreeThirtyTwoNormalWidth 10 6) :
    CanonicalBinaryFixedWordBound C
      ((surjCountExponent C : ℝ) + (3+2^(2^C)+C^2 : ℕ) + ((2^C.factorial : ℕ)+1)) := by
  have h64 (V : Subgroup (Perm (Fin 64))) (hV : IsPGroup 2 V)
      (htrans : IsPretransitive V (Fin 64)) (N : Subgroup V) [N.Normal] :
      normalGenerationNumber N ≤ 16 := by
    let : IsPretransitive V (Fin 64) := htrans
    exact binary_degree_sixty_four_normalGen_le_sixteen hNine hTen V hV (Nat.card_fin _) N
  refine @canonical_binary_fixed_word_of_remaining_cells C excessClassificationAtDegree_sixteen h32 ?_ hF16 hF32 ?_
  · intro n hn G hG ht N hN
    let : N.Normal := hN
    simpa only [Nat.card_fin] using
      normalGenerationNumber_le_card_div_four_of_degree_sixtyFour h64 hG ⟨ht⟩
        (by simpa only [Nat.card_fin] using hn) N
  · intro G hG ht _ N hN hproper
    let : N.Normal := hN
    exact normalGenerationNumber_le_five_of_card_eq_sixteen hG ⟨ht⟩ (Nat.card_fin _) N hproper

end Erdos1162

/-- info: 'Erdos1162.canonical_binary_fixed_word_of_remaining_degree_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.canonical_binary_fixed_word_of_remaining_degree_bounds
