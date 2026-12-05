module

public import Erdos1162.SubspaceDimension
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.SetLike.Fintype
import Mathlib.MeasureTheory.Measure.Real

/-!
# The rank law of a random binary subspace

`subspaceRankLaw R` is the probability measure on `ℕ` given by the dimension of a uniformly chosen
subspace of `𝔽₂^R`. Each rank event has probability equal to the fraction of subspaces whose rank
lies in it (`subspaceRankLaw_real`), so the tail of the centered dimension under this law is
`subspaceDimensionTail R w` (`subspaceRankLaw_tail`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Erdos1162

private abbrev BinarySubspace (R : ℕ) := Submodule (ZMod 2) (Fin R → ZMod 2)

private noncomputable local instance (R : ℕ) : Fintype (BinarySubspace R) := Fintype.ofFinite _

private local instance (R : ℕ) : MeasurableSpace (BinarySubspace R) := ⊤

private local instance (R : ℕ) : DiscreteMeasurableSpace (BinarySubspace R) := ⟨fun _ => trivial⟩

/-- The dimension of a uniformly sampled binary subspace of an ambient space of rank `R`. -/
noncomputable def subspaceRankLaw (R : ℕ) : Measure ℕ :=
  (((Fintype.card (BinarySubspace R) : ℝ≥0∞)⁻¹) • (Measure.count : Measure (BinarySubspace R))).map
    (fun (S : BinarySubspace R) => Module.finrank (ZMod 2) S)

instance (R : ℕ) : IsProbabilityMeasure (subspaceRankLaw R) := by
  classical
  refine ⟨?_⟩
  rw [subspaceRankLaw, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  change (Fintype.card (BinarySubspace R) : ℝ≥0∞)⁻¹ * (Fintype.card (BinarySubspace R) : ℝ≥0∞) = 1
  exact ENNReal.inv_mul_cancel
    (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card (BinarySubspace R) ≠ 0))
    (ENNReal.natCast_ne_top _)

/-- Rank events have probability equal to the fraction of subspaces with the specified ranks. -/
theorem subspaceRankLaw_real (R : ℕ) (s : Set ℕ) :
    (subspaceRankLaw R).real s =
      (Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) S ∈ s} : ℝ) /
        Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) := by
  classical
  let T : Set (BinarySubspace R) := {S | Module.finrank (ZMod 2) S ∈ s}
  let _ := Fintype.ofFinite T
  rw [measureReal_def, subspaceRankLaw, Measure.map_apply Measurable.of_discrete
    MeasurableSet.of_discrete, Measure.smul_apply]
  change (((Fintype.card (BinarySubspace R) : ℝ≥0∞)⁻¹) * Measure.count T).toReal = _
  rw [Measure.count_apply MeasurableSet.of_discrete, ← T.coe_fintypeCard]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENat.toENNReal_coe, ← Nat.card_eq_fintype_card, div_eq_inv_mul]
  rfl

/-- The centered dimension has the same tail under the rank law and the uniform count. -/
theorem subspaceRankLaw_tail (R : ℕ) (w : ℝ) :
    (subspaceRankLaw R).real {k : ℕ | w ≤ |(k : ℝ) - (R : ℝ) / 2|} =
      subspaceDimensionTail R w :=
  subspaceRankLaw_real R _

end Erdos1162
