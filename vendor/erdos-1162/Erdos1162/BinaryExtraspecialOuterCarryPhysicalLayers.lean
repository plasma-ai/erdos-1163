module

public import Erdos1162.BinaryExtraspecialOuterCarryLayers
public import Erdos1162.BinaryExtraspecialK14Orbit

/-!
# Carry state and radical on the physical binary pairs

Checks the coded spans `stateLow`, `stateHigh`, `radicalLow` and `radicalHigh` against the layer
conditions on `Fin 8 → ZMod 2`, and identifies `physicalLayers E v` with the zero and sum layers of
the point coordinates of `v`. Hence the point-coordinate carry state and radical are the model
`state` and `radical` on the actual pairs (`pointState_iff_physicalLayers`,
`pointRadical_iff_physicalLayers`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialOuterCarry

open Equiv ExtraspecialBinaryModule ExtraspecialK14

private theorem stateLow_check : ∀ a : Fin 256,
    BitVec.ofFin a ∈ codedSpan stateLow ↔ (∑ i, vector (BitVec.ofFin a) i) = 0 := by
  decide +kernel

private theorem stateHigh_check : ∀ a : Fin 256,
    BitVec.ofFin a ∈ codedSpan stateHigh ↔ inMask k14Masks.1 (BitVec.ofFin a) = true := by
  decide +kernel

private theorem radicalLow_check : ∀ a : Fin 256,
    BitVec.ofFin a ∈ codedSpan radicalLow ↔
      ((codedSpan stateHigh).all fun w => decide ((∑ i, vector w i * vector (BitVec.ofFin a) i) = 0)) =
        true := by
  decide +kernel

private theorem radicalHigh_check : ∀ a : Fin 256,
    BitVec.ofFin a ∈ codedSpan radicalHigh ↔ inMask k14Masks.2 (BitVec.ofFin a) = true := by
  decide +kernel

private theorem stateLow_mem_iff (v : Layer) :
    v ∈ submoduleOfCodes stateLow ↔ (∑ i, v i) = 0 := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  rw [mem_submoduleOfCodes]
  simpa only [BitVec.ofFin_toFin] using stateLow_check a.toFin

private theorem stateHigh_mem_iff (v : Layer) :
    v ∈ submoduleOfCodes stateHigh ↔ carryMaskMem k14Masks.1 v := by
  apply (carryMaskMem_iff (M := submoduleOfCodes stateHigh) ?_).symm
  intro a
  rw [mem_submoduleOfCodes]
  simpa only [BitVec.ofFin_toFin] using stateHigh_check a.toFin

private theorem radicalLow_mem_iff (v : Layer) :
    v ∈ submoduleOfCodes radicalLow ↔ orthogonalK14 v := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  rw [mem_submoduleOfCodes]
  have hc := radicalLow_check a.toFin
  rw [BitVec.ofFin_toFin] at hc
  rw [hc]
  constructor
  · intro h w hw
    have hm := stateHigh_check w.toFin
    rw [BitVec.ofFin_toFin] at hm
    exact of_decide_eq_true (List.all_eq_true.mp h w (hm.mpr hw))
  · intro h
    apply List.all_eq_true.mpr
    intro w hw
    have hm := stateHigh_check w.toFin
    rw [BitVec.ofFin_toFin] at hm
    exact decide_eq_true (h w (hm.mp hw))

private theorem radicalHigh_mem_iff (v : Layer) :
    v ∈ submoduleOfCodes radicalHigh ↔ carryMaskMem k14Masks.2 v := by
  apply (carryMaskMem_iff (M := submoduleOfCodes radicalHigh) ?_).symm
  intro a
  rw [mem_submoduleOfCodes]
  simpa only [BitVec.ofFin_toFin] using radicalHigh_check a.toFin

variable {X : Type} {U : Subgroup (Perm X)} (E : CyclicBlockCoordinates U 2 (Fin 8))

private theorem physicalLayers_eq (v : X → ZMod 2) :
    physicalLayers E v =
      (zeroLayer (E.octetPointCoordinates v),sumLayer (E.octetPointCoordinates v)) := by
  apply Prod.ext <;> funext i
  · change v (E.coordinateEquiv (i,0)) = v (E.octetPointLabels.symm (eightPairPointIndex (i,0)))
    rw [E.octetPointLabels_symm_eightPairPointIndex]
  · change v (E.coordinateEquiv (i,0)) + v (E.coordinateEquiv (i,1)) =
      v (E.octetPointLabels.symm (eightPairPointIndex (i,0))) +
        v (E.octetPointLabels.symm (eightPairPointIndex (i,1)))
    rw [E.octetPointLabels_symm_eightPairPointIndex,E.octetPointLabels_symm_eightPairPointIndex]

/-- The point-coordinate carry state is the model state on the actual pairs. -/
theorem pointState_iff_physicalLayers (v : X → ZMod 2) :
    pointState (E.octetPointCoordinates v) ↔ physicalLayers E v ∈ state := by
  rw [pointState_iff_zeroLayer_sumLayer,physicalLayers_eq E]
  simp only [state,Submodule.mem_prod,stateLow_mem_iff,stateHigh_mem_iff]

/-- The point-coordinate carry radical is the model radical on the actual pairs. -/
theorem pointRadical_iff_physicalLayers (v : X → ZMod 2) :
    pointRadical (E.octetPointCoordinates v) ↔ physicalLayers E v ∈ radical := by
  rw [pointRadical_iff_zeroLayer_sumLayer,physicalLayers_eq E]
  simp only [radical,Submodule.mem_prod,radicalLow_mem_iff,radicalHigh_mem_iff]

/-- info: 'Erdos1162.ExtraspecialOuterCarry.pointState_iff_physicalLayers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointState_iff_physicalLayers

/-- info: 'Erdos1162.ExtraspecialOuterCarry.pointRadical_iff_physicalLayers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointRadical_iff_physicalLayers

end Erdos1162.ExtraspecialOuterCarry
