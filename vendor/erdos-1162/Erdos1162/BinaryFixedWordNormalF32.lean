module

public import Erdos1162.BinaryFixedWordBoundary
public import Erdos1162.BinaryDegreeSixteenNormalFDispatch
public import Erdos1162.BinaryDegreeThirtyTwoExcessTwoAssembly
public import Erdos1162.BinaryDegreeThirtyTwoStrongProfile
public import Erdos1162.BinaryRankNineRankSixTopWidth
public import Erdos1162.BinaryRankTenRankSixTopWidth
public import Erdos1162.LargeTransitiveOrbitCount
import Mathlib.Tactic

/-!
# Coarse subgroup count from the degree-32 Normal-F profile

Supplies both degree-32 normal-width inputs, so the canonical binary fixed-word bound needs only the
degree-32 Normal-F profile `QuotientLogBoundAtDegree 32`
(`canonical_binary_fixed_word_of_normalF32`), and the same profile gives the ordinary coarse count
(`ordinary_coarse_count_of_normalF32`). For every `δ > 0`, the number of subgroups of `S_n` is
eventually at most `2^((1/16 + δ) n²)` (`ordinary_coarse_count`).
-/

public section

open Equiv Filter MulAction

namespace Erdos1162

open BinaryNormalF BinaryPositiveEpimorphism

/-- The bounded canonical fixed-word estimate requires only the degree-32
Normal-F profile. Both actual normal-width inputs are supplied internally. -/
theorem canonical_binary_fixed_word_of_normalF32 (C : ℕ)
    (hF32 : QuotientLogBoundAtDegree 32) :
    CanonicalBinaryFixedWordBound C
      ((surjCountExponent C : ℝ) + (3+2^(2^C)+C^2 : ℕ) + ((2^C.factorial : ℕ)+1)) :=
  canonical_binary_fixed_word_of_remaining_degree_bounds C excessClassificationAtDegree_thirtyTwo
    normalFTarget_degree_sixteen hF32 binary_degreeThirtyTwo_normalWidth_nine binary_degreeThirtyTwo_normalWidth_ten

/-- The ordinary coarse count follows from the same literal degree-32 profile. -/
theorem ordinary_coarse_count_of_normalF32 (hF32 : QuotientLogBoundAtDegree 32)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  apply ordinary_coarse_count_of_canonical_binary_words _ δ hδ
  intro C
  exact ⟨_,by positivity,canonical_binary_fixed_word_of_normalF32 C hF32⟩

/-- For every positive slack, the number of actual subgroups of the symmetric
group eventually satisfies the ordinary quadratic upper bound. -/
theorem ordinary_coarse_count (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) :=
  ordinary_coarse_count_of_normalF32 normalFTarget_degree_thirty_two δ hδ

/-- info: 'Erdos1162.canonical_binary_fixed_word_of_normalF32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_binary_fixed_word_of_normalF32

/-- info: 'Erdos1162.ordinary_coarse_count_of_normalF32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinary_coarse_count_of_normalF32

/-- info: 'Erdos1162.ordinary_coarse_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinary_coarse_count

end Erdos1162
