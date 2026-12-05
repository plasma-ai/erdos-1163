module

public import Erdos1162.BinaryExtraspecialK14Orbit
public import Erdos1162.BinaryExtraspecialK14Coordinates
public import Erdos1162.BinaryParityGraphRecovery
public import Erdos1162.NumberedBinaryPairFrame
import Mathlib.Tactic

/-!
# Physical K14 state from the pinned zero graph

`map_physicalLayers_eq_state_of_pinned_zero_graph` shows that a binary module whose pair-sum layer
is the K14 module `moduleBasis 5`, whose pair-constant layer is the parity module `moduleBasis 13`,
and whose pinned pair coordinates form the zero graph has the native physical `state` as its image
under `physicalLayers`, the form used by the orbit and square certificates.
-/

public section

open Equiv
open scoped BigOperators

namespace Erdos1162.ExtraspecialK14

open ExtraspecialBinaryModule BinaryParityGraph

private theorem stateLow_iff_parity (a : Fin 8 → ZMod 2) :
    a ∈ submoduleOfCodes stateLow ↔ parity a = 0 := by
  obtain ⟨w,rfl⟩ := vector_surjective a
  rw [mem_submoduleOfCodes]
  have h : ∀ w : Fin 256, BitVec.ofFin w ∈ codedSpan stateLow ↔ parity (vector (BitVec.ofFin w)) = 0 := by
    decide +kernel
  exact h w.toFin

private theorem stateHigh_eq_row5 : submoduleOfCodes stateHigh = submoduleOfCodes (moduleBasis 5) := by
  ext a
  obtain ⟨w,rfl⟩ := vector_surjective a
  rw [mem_submoduleOfCodes,mem_submoduleOfCodes]
  have h : ∀ w : Fin 256, BitVec.ofFin w ∈ codedSpan stateHigh ↔ BitVec.ofFin w ∈ codedSpan (moduleBasis 5) := by
    decide +kernel
  exact h w.toFin

private theorem row13_eq_parity : submoduleOfCodes (moduleBasis 13) = parity.ker := by
  ext a
  obtain ⟨w,rfl⟩ := vector_surjective a
  rw [mem_submoduleOfCodes,LinearMap.mem_ker]
  have h : ∀ w : Fin 256, BitVec.ofFin w ∈ codedSpan (moduleBasis 13) ↔ parity (vector (BitVec.ofFin w)) = 0 := by
    decide +kernel
  exact h w.toFin

private theorem state_mem_iff (z : Layers) : z ∈ state ↔
    parity z.1 = 0 ∧ z.2 ∈ submoduleOfCodes (moduleBasis 5) := by
  change (z.1 ∈ submoduleOfCodes stateLow ∧ z.2 ∈ submoduleOfCodes stateHigh) ↔ _
  rw [stateLow_iff_parity,stateHigh_eq_row5]

private def lowerParity : (Fin 16 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  parity.comp (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castAdd 8 : Fin 8 → Fin 16))

private theorem lowerParity_columnInclusion_zero :
    lowerParity.comp (ExtraspecialPairConfiguration.columnInclusion 0) = 0 := by
  have h : ∀ j : Fin 10,
      lowerParity (ExtraspecialPairConfiguration.columnInclusion 0 (Pi.single j 1)) = 0 := by
    decide +kernel
  apply LinearMap.pi_ext
  intro i a
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide +kernel) a with rfl | rfl
  · simp
  · exact h i

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

private theorem physical_zeroParity_of_pinned_membership (v : I → ZMod 2)
    (h : (E.relabelBlocks pinnedToNative.symm).pairCoordinates v ∈
      (ExtraspecialPairConfiguration.columnInclusion 0).range) :
    parity (physicalLayers E v).1 = 0 := by
  obtain ⟨a,ha⟩ := LinearMap.mem_range.mp h
  have hp := congrArg (fun f : (Fin 10 → ZMod 2) →ₗ[ZMod 2] ZMod 2 => f a) lowerParity_columnInclusion_zero
  change lowerParity (ExtraspecialPairConfiguration.columnInclusion 0 a) = 0 at hp
  rw [ha] at hp
  change (∑ i, (E.relabelBlocks pinnedToNative.symm).pairCoordinates v (Fin.castAdd 8 i)) = 0 at hp
  simp only [CyclicBlockCoordinates.pairCoordinates_left, CyclicBlockCoordinates.relabelBlocks,
    CyclicBlockCoordinates.reindex_coordinateEquiv, Equiv.symm_symm] at hp
  change (∑ i, v (E.coordinateEquiv (i,0))) = 0
  exact ((Fintype.sum_equiv pinnedToNative _ _ (fun _ => rfl)).symm.trans hp)

/-- The actual pinned zero graph and both literal layers identify the native
physical state used by the orbit and square certificates. -/
theorem map_physicalLayers_eq_state_of_pinned_zero_graph
    (W : Submodule (ZMod 2) (I → ZMod 2))
    (hS : E.pairSumLayer W = submoduleOfCodes (moduleBasis 5))
    (hL : E.pairConstantLayer W = submoduleOfCodes (moduleBasis 13))
    (hGraph : W.map (E.relabelBlocks pinnedToNative.symm).pairCoordinates =
      (ExtraspecialPairConfiguration.columnInclusion 0).range) :
    W.map (physicalLayers E) = state := by
  have hV (v : I → ZMod 2) (hv : v ∈ W) : parity (physicalLayers E v).1 = 0 := by
    apply physical_zeroParity_of_pinned_membership E v
    rw [← hGraph]
    exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  ext z
  rw [state_mem_iff]
  constructor
  · intro hz
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
    refine ⟨hV v hv,?_⟩
    change E.pairSum v ∈ submoduleOfCodes (moduleBasis 5)
    rw [← hS]
    exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  · rintro ⟨ha,hb⟩
    have hb' : z.2 ∈ E.pairSumLayer W := hS.symm ▸ hb
    obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp hb'
    let q := z.1 - (physicalLayers E v).1
    have hq : q ∈ E.pairConstantLayer W := by
      rw [hL,row13_eq_parity,LinearMap.mem_ker]
      change parity (z.1 - (physicalLayers E v).1) = 0
      rw [map_sub,ha,hV v hv,sub_zero]
    have hqW : E.pairConstant q ∈ W := hq
    refine Submodule.mem_map.mpr ⟨v + E.pairConstant q,W.add_mem hv hqW,?_⟩
    rw [map_add]
    have hqLow : (physicalLayers E (E.pairConstant q)).1 = q := by
      funext i
      change q (E.coordinateEquiv.symm (E.coordinateEquiv (i,0))).1 = q i
      rw [E.coordinateEquiv.symm_apply_apply]
    have hqHigh : (physicalLayers E (E.pairConstant q)).2 = 0 := by
      change E.pairSum (E.pairConstant q) = 0
      apply LinearMap.mem_ker.mp
      rw [E.pairSum_ker_eq_range_pairConstant]
      exact ⟨q,rfl⟩
    apply Prod.ext
    · change (physicalLayers E v).1 + (physicalLayers E (E.pairConstant q)).1 = z.1
      rw [hqLow]
      exact add_sub_cancel _ _
    · change E.pairSum v + (physicalLayers E (E.pairConstant q)).2 = z.2
      rw [hqHigh,add_zero]
      exact he

/-- info: 'Erdos1162.ExtraspecialK14.map_physicalLayers_eq_state_of_pinned_zero_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_physicalLayers_eq_state_of_pinned_zero_graph

end Erdos1162.ExtraspecialK14
