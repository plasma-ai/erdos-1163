module

public import Erdos1162.NilpotentOrbitDecomposition
public import Erdos1162.OddNilpotentOrbitCount

/-!
# Bounded nilpotent count from the binary count

`bounded_nilpotent_card_of_bounded_binary` shows that a bound
`|BoundedBinaryFamily T b| ≤ 2^(b²/16 + A b log₂(b + 2))` at every orbit cutoff `T` gives a bound of
the same form for `BoundedNilpotentFamily T b`. The odd estimate and the labelled binary-odd
decomposition are unconditional, so the binary count is the only remaining input.
-/

public section

namespace Erdos1162

/-- The binary count is the remaining input to the bounded nilpotent estimate.
The odd estimate and the labelled binary-odd decomposition are unconditional. -/
theorem bounded_nilpotent_card_of_bounded_binary
    (hBinary : ∀ T : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℕ,
      (Nat.card (BoundedBinaryFamily T b):ℝ) ≤
        (2:ℝ)^((b:ℝ)^2/16+A*b*Real.logb 2 (b+2))) :
    ∀ T : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℕ,
      (Nat.card (BoundedNilpotentFamily T b):ℝ) ≤
        (2:ℝ)^((b:ℝ)^2/16+A*b*Real.logb 2 (b+2)) := by
  intro T
  obtain ⟨A,hA,hBin⟩ := hBinary T
  obtain ⟨B,hB,hOdd⟩ := exists_card_boundedOddNilpotentFamily_le T
  exact ⟨A+B+5,by positivity,bounded_nilpotent_card_of_binary_and_odd hA hB hBin hOdd⟩

/-- info: 'Erdos1162.bounded_nilpotent_card_of_bounded_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_nilpotent_card_of_bounded_binary

end Erdos1162
