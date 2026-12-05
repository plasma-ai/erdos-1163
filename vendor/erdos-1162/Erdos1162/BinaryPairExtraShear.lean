module

public import Erdos1162.PullbackDifferences
public import Erdos1162.BinaryPairTriangularLeading

/-!
# Leading effect of the extra top shear

For a lift `u` of the extra top shear on sixteen Boolean block labels, `shift u w - w` moves an odd
leading coordinate `a < 8` of a block function to `shearTarget a`
(`top_hasLeading_shift_sub_extra`). The same holds in both layers of the two-layer pair coordinates,
where the offset of the lift contributes only to the lower layer
(`pair_hasLeading_shift_sub_extra`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth
open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- The extra top shear has its leading effect on the actual block
function module in the original Boolean labels. -/
theorem top_hasLeading_shift_sub_extra
    (e : I ≃ Fin 16) (u : U)
    (hu : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    (w : I → ZMod 2) (a : Fin 16)
    (hw : IsLeadingCoordinate (ungradedCoordinates e) w a)
    (hodd : a.val % 2 = 1) (hsmall : a.val < 8) :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    IsLeadingCoordinate (ungradedCoordinates e) (shift u w - w)
      (shearTarget a) := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let z : Fin 16 → ZMod 2 := fun j => w (e.symm j)
  have hrow : (fun j => (shift u w - w) (e.symm j)) = (fun j => z (shear j)) - z := by
    funext j
    change w (F.blockPerm u⁻¹ (e.symm j)) - w (e.symm j) = _
    rw [hu]
    rfl
  have he : ungradedCoordinates e (shift u w - w) =
      pullbackDifference shear (ungradedCoordinates e w) := by
    change moebiusTransform (fun j => (shift u w - w) (e.symm j)) =
      moebiusTransform ((fun j => moebiusTransform (moebiusTransform z) (shear j)) - moebiusTransform (moebiusTransform z))
    rw [hrow, moebiusTransform_involutive]
  change IsLeadingPosition
    (ungradedCoordinates e (shift u w - w)) (shearTarget a)
  rw [he]
  have hdigits := zero_mem_digitSet_and_three_notMem_digitSet_iff.mpr ⟨hodd, hsmall⟩
  exact isLeadingPosition_pullbackDifference_shear hw hdigits.1 hdigits.2

/-- An original lift of the extra top shear has the same leading effect
in both original pair layers. Its offset contributes only to the lower layer. -/
theorem pair_hasLeading_shift_sub_extra
    (e : I ≃ Fin 16) (u : U)
    (hu : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    (w : X → ZMod 2) (a : Fin 16) (layer : Bool)
    (hw : IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w
      (if layer then Fin.natAdd 16 a else Fin.castAdd 16 a))
    (hodd : a.val % 2 = 1) (hsmall : a.val < 8) :
    IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap
      (shift u w - w)
      (if layer then Fin.natAdd 16 (shearTarget a) else Fin.castAdd 16 (shearTarget a)) := by
  obtain ⟨A, hcoord⟩ := F.pairPolynomialCoordinates_shift_sub_eq_pullbackDifference e u shear hu w
  let z := (F.pairPolynomialCoordinates e w).1
  let s := (F.pairPolynomialCoordinates e w).2
  let D := pullbackDifference shear
  have hdigits := zero_mem_digitSet_and_three_notMem_digitSet_iff.mpr ⟨hodd, hsmall⟩
  change IsLeadingPosition (stackingEquiv
    (F.pairPolynomialCoordinates e (shift u w - w))) _
  rw [hcoord]
  cases layer
  · change IsLeadingPosition (Fin.append (D z + A s) (D s))
      (Fin.castAdd 16 (shearTarget a))
    have hz : IsLeadingPosition (Fin.append z s) (Fin.castAdd 16 a) := hw
    obtain ⟨hz, hs⟩ := isLeadingPosition_append_castAdd_iff.mp hz
    rw [hs, map_zero, map_zero, add_zero]
    exact isLeadingPosition_append_castAdd_iff.mpr
      ⟨isLeadingPosition_pullbackDifference_shear hz hdigits.1 hdigits.2, rfl⟩
  · change IsLeadingPosition (Fin.append (D z + A s) (D s))
      (Fin.natAdd 16 (shearTarget a))
    have hs : IsLeadingPosition (Fin.append z s) (Fin.natAdd 16 a) := hw
    exact isLeadingPosition_append_natAdd_iff.mpr
      (isLeadingPosition_pullbackDifference_shear (isLeadingPosition_append_natAdd_iff.mp hs) hdigits.1 hdigits.2)

end Erdos1162.CyclicBlockCoordinates
