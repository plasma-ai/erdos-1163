module

public import Erdos1162.BoundedOddNilpotentCount
import Erdos1162.OddSubdirectCount
import Mathlib.Tactic.Positivity

/-! Nilpotent groups of odd order with bounded orbits.

For natural numbers `C` and `b`, let `𝓞_C(b)` be the set of nilpotent subgroups `H ≤ S_b` of odd
order all of whose orbits on `[b]` have fewer than `C` points. Then
`|𝓞_C(b)| ≤ 2^(b² / 16 + B b log₂(b + 2))` with `B = 2^(C!) + 3 + C! + (C!)²`.

The reduction `BoundedOddNilpotentCount.card_le` gives this bound from the local count bound
`OddSubdirectCountBound`, by encoding each group through its orbits, the groups it induces on
them and a nilpotent subdirect subgroup of their product. The local count bound holds by the count
of nilpotent subdirect products of transitive nilpotent groups of odd order. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- **Nilpotent groups of odd order with bounded orbits.** For all natural numbers `C` and `b`,
the nilpotent subgroups of `S_b` of odd order all of whose orbits have fewer than `C` points number
at most `2^(b² / 16 + B b log₂(b + 2))`, with `B = 2^(C!) + 3 + C! + (C!)²`. -/
theorem card_boundedOddNilpotentFamily_le (C b : ℕ) :
    (Nat.card (BoundedOddNilpotentFamily C b) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + ((2 : ℝ) ^ C.factorial + 3 + C.factorial + C.factorial ^ 2) *
        b * Real.logb 2 (b + 2)) := by
  have h := BoundedOddNilpotentCount.card_le oddSubdirectCountBound C b
  push_cast at h
  exact h

/-- **Nilpotent groups of odd order with bounded orbits.** For every natural number `C` there is
a real `B ≥ 0` such that for every `b`, the nilpotent subgroups of `S_b` of odd order all of whose
orbits have fewer than `C` points number at most `2^(b² / 16 + B b log₂(b + 2))`. -/
theorem exists_card_boundedOddNilpotentFamily_le (C : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b : ℕ, (Nat.card (BoundedOddNilpotentFamily C b) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + B * b * Real.logb 2 (b + 2)) :=
  ⟨(2 : ℝ) ^ C.factorial + 3 + C.factorial + C.factorial ^ 2, by positivity,
    card_boundedOddNilpotentFamily_le C⟩

end Erdos1162
