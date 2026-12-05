module

public import Erdos1162.BoundedOrbitNilpotentCount
public import Erdos1162.CanonicalBinaryWordCount
public import Erdos1162.BoundedNilpotentCount

/-!
# Coarse bounded-orbit count from canonical binary words

`bounded_coarse_count_of_canonical_binary_words` shows that at a fixed orbit cutoff `T` the
canonical binary word estimate `CanonicalBinaryFixedWordBound T A` gives the coarse bound
`|BoundedOrbitCount.Family T n| ≤ 2^((1/16 + δ) n²)` for every `δ > 0` and all large `n`.
-/

public section

set_option autoImplicit false

open Equiv Filter

namespace Erdos1162

/-- At a fixed orbit cutoff the canonical binary word estimate gives the
coarse upper bound for all labelled subgroups. -/
theorem bounded_coarse_count_of_canonical_binary_words (T : ℕ)
    (hword : ∃ A : ℝ, 0 ≤ A ∧ CanonicalBinaryFixedWordBound T A) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (BoundedOrbitCount.Family T n):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  obtain ⟨A,hA,hword⟩ := hword
  obtain ⟨B,hB,hBin⟩ := bounded_binary_card_of_fixed_word_count
    ⟨A,hA,BinaryFixedWordBound.of_canonical hword⟩
  obtain ⟨D,hD,hOdd⟩ := exists_card_boundedOddNilpotentFamily_le T
  have hNil := bounded_nilpotent_card_of_binary_and_odd hB hD hBin hOdd
  exact BoundedOrbitCount.coarse_of_labelled_nilpotent_count T (B+D+5) (by positivity) hNil δ hδ

end Erdos1162

/-- info: 'Erdos1162.bounded_coarse_count_of_canonical_binary_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_coarse_count_of_canonical_binary_words
