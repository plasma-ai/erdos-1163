module

public import Erdos1162.BinaryKernelAugmentation
import Mathlib.Tactic

/-!
# Cardinality of the binary kernel augmentation

For a 2-group `U` acting on pair blocks and a normal subgroup `B` of `U` contained in the block
kernel, let `M` be the normal space of `B` and `R` its binary augmentation under the block top.
`card_normalSpace_eq_pow_normalGen_mul_augmentation` gives
`|M| = 2^(normalGenerationNumber B) · |R|`. After a linear change of coordinates,
`map_augmentation_eq_of_cardinality` identifies the transported augmentation with any containing
subspace of the predicted size.
-/

public section

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- The exact relative Burnside index becomes the cardinality ratio of the
actual flip space and its augmentation. -/
theorem card_normalSpace_eq_pow_normalGen_mul_augmentation
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    Nat.card (F.normalSpace B hB) = 2^normalGenerationNumber B * Nat.card (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)) := by
  let D := relativeBurnsideDenominator B
  let hDB : D ≤ B := relativeBurnsideDenominator_le B
  have h := D.relIndex_mul_card B
  rw [inf_of_le_left hDB,relativeBurnside_relIndex_eq_pow_normalGen hU B] at h
  rw [← F.normalSpace_relativeDenominator_eq_augmentation B hB,F.card_normalSpace_eq,F.card_normalSpace_eq]
  exact h.symm

/-- An augmentation inclusion into a model of the exact predicted size is equality. -/
theorem map_augmentation_eq_of_cardinality {J : Type} [Finite J]
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel)
    (L : (I → ZMod 2) ≃ₗ[ZMod 2] (J → ZMod 2))
    (R : Submodule (ZMod 2) (J → ZMod 2))
    (hle : (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)).map L.toLinearMap ≤ R)
    (hcard : Nat.card ((F.normalSpace B hB).map L.toLinearMap) = 2^normalGenerationNumber B * Nat.card R) :
    (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)).map L.toLinearMap = R := by
  let W := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range W
  have hW := Nat.card_congr (L.submoduleMap W).toEquiv
  have hA := Nat.card_congr (L.submoduleMap A).toEquiv
  have h := F.card_normalSpace_eq_pow_normalGen_mul_augmentation hU B hB
  change Nat.card W = 2^normalGenerationNumber B * Nat.card A at h
  rw [hW,hA,hcard] at h
  have hc := (Nat.mul_left_cancel (by positivity : 0 < (2:ℕ)^normalGenerationNumber B) h).symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  let : Fintype (A.map L.toLinearMap) := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := ↥(A.map L.toLinearMap)),Nat.card_eq_fintype_card (α := ↥R),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(A.map L.toLinearMap)),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥R),ZMod.card] at hc
  exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hc

end Erdos1162.CyclicBlockCoordinates
