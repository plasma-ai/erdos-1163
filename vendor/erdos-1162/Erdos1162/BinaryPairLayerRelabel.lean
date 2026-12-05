module

public import Erdos1162.BinaryPairWidth
public import Erdos1162.BinaryPairFrameReorientation
public import Erdos1162.BinaryPairReindexFlipSpace

/-!
# Pair layers under reorientation and block relabelling

Reorienting pair coordinates leaves the pair sum, the pair constants and both pair layers of a
module unchanged (`pairSumLayer_reorient`, `pairConstantLayer_reorient`). Relabelling the blocks by
`e` transports the pair layers and the kernel flip space along the induced linear equivalence
(`pairSumLayer_reindexBlocks`, `normalSpace_top_reindexBlocks`) and keeps zero-offset lifts for the
whole top (`zeroLiftTop_reindexBlocks`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I J : Type} {U : Subgroup (Perm X)} (E : CyclicBlockCoordinates U 2 I)

/-- A physical pair flip only interchanges the two summands in the pair sum. -/
theorem pairSum_reorient (a : I → ZMod 2) : (E.reorient a).pairSum = E.pairSum := by
  apply LinearMap.ext
  intro f
  funext i
  change f (E.coordinateEquiv (i,0+a i)) + f (E.coordinateEquiv (i,1+a i)) =
    f (E.coordinateEquiv (i,0)) + f (E.coordinateEquiv (i,1))
  rcases (show ∀ b : ZMod 2, b=0 ∨ b=1 by decide +kernel) (a i) with h | h
  · rw [h, add_zero, add_zero]
  · rw [h, zero_add, show (1:ZMod 2)+1=0 by decide +kernel, add_comm]

theorem pairConstant_reorient (a : I → ZMod 2) : (E.reorient a).pairConstant = E.pairConstant := rfl

theorem pairSumLayer_reorient (a : I → ZMod 2) (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (E.reorient a).pairSumLayer W = E.pairSumLayer W := by
  simp only [pairSumLayer, E.pairSum_reorient]

theorem pairConstantLayer_reorient (a : I → ZMod 2) (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (E.reorient a).pairConstantLayer W = E.pairConstantLayer W := by
  simp only [pairConstantLayer, E.pairConstant_reorient]

theorem pairSumLayer_reindexBlocks (e : I ≃ J) (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (E.relabelBlocks e).pairSumLayer W =
      (E.pairSumLayer W).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap := by
  rw [pairSumLayer,pairSumLayer, ← Submodule.map_comp]
  rfl

theorem pairConstantLayer_reindexBlocks (e : I ≃ J) (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (E.relabelBlocks e).pairConstantLayer W =
      (E.pairConstantLayer W).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap := by
  apply SetLike.ext
  intro v
  constructor
  · intro hv
    let w : I → ZMod 2 := fun i => v (e i)
    refine Submodule.mem_map.mpr ⟨w, ?_, ?_⟩
    · exact hv
    · funext j
      change v (e (e.symm j)) = v j
      rw [Equiv.apply_symm_apply]
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    change (E.relabelBlocks e).pairConstant (fun j => w (e.symm j)) ∈ W
    have this : (E.relabelBlocks e).pairConstant (fun j => w (e.symm j)) = E.pairConstant w := by
      funext x
      change w (e.symm (e (E.coordinateEquiv.symm x).1)) = w (E.coordinateEquiv.symm x).1
      rw [Equiv.symm_apply_apply]
    rw [this]
    exact hw

theorem normalSpace_top_reindexBlocks (e : I ≃ J) :
    (E.relabelBlocks e).normalSpace (E.relabelBlocks e).blockKernel le_rfl =
      (E.normalSpace E.blockKernel le_rfl).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap := by
  simpa only [E.top_ker_reindexBlocks e] using E.normalSpace_reindexBlocks e E.blockKernel le_rfl

/-- A split frame retains actual zero-offset lifts after renaming its blocks. -/
theorem zeroLiftTop_reindexBlocks (e : I ≃ J) (hzero : E.zeroLiftTop = ⊤) :
    (E.relabelBlocks e).zeroLiftTop = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨u,rfl⟩ := (E.relabelBlocks e).blockPerm.rangeRestrict_surjective t
  have h : E.blockPerm.rangeRestrict u ∈ E.zeroLiftTop := by rw [hzero]; exact Subgroup.mem_top _
  obtain ⟨v,hv,hvzero⟩ := h
  refine ⟨v,?_ ,?_⟩
  · apply Subtype.ext
    change e.permCongrHom (E.blockPerm v) = e.permCongrHom (E.blockPerm u)
    exact congrArg e.permCongrHom (congrArg Subtype.val hv)
  · funext j
    rw [show (E.relabelBlocks e).displacement v = E.displacement v ∘ e.symm from
      E.reindex_displacement e v,hvzero]
    rfl

end Erdos1162.CyclicBlockCoordinates
