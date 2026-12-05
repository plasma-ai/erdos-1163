module

public import Erdos1162.NumberedBinaryPairFrame
public import Erdos1162.BinaryKernelAugmentation
import Mathlib.Tactic

/-!
# Flip spaces under block relabeling

Relabeling the blocks of binary pair coordinates by `e : I ≃ J` keeps the block kernel
(`top_ker_reindexBlocks`) and sends the flip space of every kernel subgroup to its image under the
induced linear equivalence of coordinates (`normalSpace_reindexBlocks`).
-/

public section

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X I J : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

@[simp] theorem top_ker_reindexBlocks (e : I ≃ J) : (F.relabelBlocks e).blockKernel = F.blockKernel :=
  F.reindex_blockKernel e

/-- Block relabeling sends the actual flip space to its linear coordinate image. -/
theorem normalSpace_reindexBlocks (e : I ≃ J) (B : Subgroup U) (hB : B ≤ F.blockKernel) :
    (F.relabelBlocks e).normalSpace B ((F.top_ker_reindexBlocks e).symm ▸ hB) =
      (F.normalSpace B hB).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap := by
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  ext v
  change (∃ b : B, (F.relabelBlocks e).displacement b.val = v) ↔
    v ∈ (F.normalSpace B hB).map L.toLinearMap
  constructor
  · rintro ⟨b,rfl⟩
    exact Submodule.mem_map.mpr
      ⟨F.displacement b.val,⟨b,rfl⟩,(F.reindex_displacement e b.val).symm⟩
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
    change ∃ b : B, F.displacement b.val = u at hu
    obtain ⟨b,rfl⟩ := hu
    exact ⟨b,F.reindex_displacement e b.val⟩

end Erdos1162.CyclicBlockCoordinates
