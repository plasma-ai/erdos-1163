module

public import Erdos1162.CyclicBlockCoordinateExistence
public import Erdos1162.BinaryPermutationGeneration
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Canonical labels for eight blocks of two points

Labels the point `(i, b)` of eight binary blocks by `i + 8 b` (`eightPairPointIndex`) and transports
this labelling to the sixteen points of a binary frame on eight blocks (`octetPointLabels`,
`octetPointCoordinates`). A shifted function read in these labels is the original function read at
the block image and displaced bit of `u⁻¹` (`octetPointCoordinates_shift_eightPairPointIndex`).
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- The point `(i, b)` of eight blocks of two points is labelled `i + 8 * b`. -/
def eightPairPointIndex : (Fin 8 × ZMod 2) ≃ Fin 16 :=
  (Equiv.prodComm (Fin 8) (ZMod 2)).trans
    ((Equiv.prodCongr (ZMod.finEquiv 2).symm.toEquiv (Equiv.refl (Fin 8))).trans
      finProdFinEquiv)

namespace CyclicBlockCoordinates

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- Labels of the sixteen points of a binary frame on eight blocks. -/
def octetPointLabels : X ≃ Fin 16 :=
  Equiv.trans F.coordinateEquiv.symm eightPairPointIndex

@[simp] theorem octetPointLabels_frame (j : Fin 8) (c : ZMod 2) :
    F.octetPointLabels (F.coordinateEquiv (j, c)) = eightPairPointIndex (j, c) := by
  simp [octetPointLabels]

@[simp] theorem octetPointLabels_symm_eightPairPointIndex (j : Fin 8) (c : ZMod 2) :
    F.octetPointLabels.symm (eightPairPointIndex (j, c)) = F.coordinateEquiv (j, c) := by
  rw [Equiv.symm_apply_eq, octetPointLabels_frame]

/-- Functions on the points of the frame, read in the label order. -/
abbrev octetPointCoordinates : (X → ZMod 2) ≃ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.symm F.octetPointLabels)

theorem octetPointCoordinates_shift_eightPairPointIndex (u : U) (w : X → ZMod 2) (j : Fin 8)
    (c : ZMod 2) :
    F.octetPointCoordinates (BinaryPermutationGeneration.shift u w) (eightPairPointIndex (j, c)) =
      F.octetPointCoordinates w (eightPairPointIndex (F.blockPerm u⁻¹ j, c + F.displacement u⁻¹ j)) := by
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    octetPointLabels_symm_eightPairPointIndex, BinaryPermutationGeneration.shift_apply]
  congr 1
  exact F.apply_coordinateEquiv u⁻¹ j c

end CyclicBlockCoordinates

end Erdos1162
