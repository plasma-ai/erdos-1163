module

public import Erdos1162.BoundedOrbitNilpotentGeneration
public import Erdos1162.ParallelChiefGeneration

/-!
# Coarse orbit-bounded count from the labelled nilpotent count

For an orbit cutoff `C`, assume `|NilpotentOrbitFamily C b| ≤ 2^(b²/16 + A b log₂(b + 2))` for some
`A ≥ 0` and every degree `b`. Then `coarse_of_labelled_nilpotent_count` gives
`|Family C b| ≤ 2^((1/16 + δ)b²)` for every `δ > 0` and all sufficiently large `b`.
-/

public section

namespace Erdos1162.BoundedOrbitCount

/-- A labelled nilpotent subgroup count gives the eventual coarse bound for all
subgroups with the same orbit cutoff. -/
theorem coarse_of_labelled_nilpotent_count (C : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hNil : ∀ b : ℕ, (Nat.card (NilpotentOrbitFamily C b) : ℝ) ≤
      (2 : ℝ)^((b : ℝ)^2/16 + A*b*Real.logb 2 (b+2))) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in Filter.atTop, (Nat.card (Family C b) : ℝ) ≤ (2 : ℝ)^((1/16+δ)*(b : ℝ)^2) :=
  coarse_of_nilpotent_core C _ (nilpotentGeneration C) A hA hNil δ hδ

end Erdos1162.BoundedOrbitCount

/-- info: 'Erdos1162.BoundedOrbitCount.coarse_of_labelled_nilpotent_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BoundedOrbitCount.coarse_of_labelled_nilpotent_count
