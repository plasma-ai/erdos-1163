module

public import Erdos1162.BinaryHighTopKernelProfile
public import Erdos1162.BinaryHighTopMaskDispatch

/-!
# Checked model for large rank-five pair tops

If every element of the abelianization of `U` squares to one, the same holds in the abelianization
of its block top (`top_abelianization_pow_two_of_pow_two`). For a 2-group `U` of rank at least five
satisfying this hypothesis, suppose the pair top acts transitively on eight blocks and has order
greater than `32`. Some relabelling identifies the top with a census row containing `finBlock` and
the kernel flip space and its augmentation with the masks of a checked `RankFivePair`
(`large_top_rank_five_model_dispatch`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction TreeSylowEight BinaryPermutationGeneration ExtraspecialBinaryModule BinaryHighTop

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] in
/-- The abelianization of the actual top inherits square-triviality. -/
theorem top_abelianization_pow_two_of_pow_two
    (hexp : ∀ a : Abelianization U, a^2 = 1) :
    ∀ a : Abelianization F.blockPerm.range, a^2 = 1 := by
  intro a
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (commutator F.blockPerm.range) a
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  change Abelianization.of (F.blockPerm.rangeRestrict u)^2 = 1
  rw [← Abelianization.map_of,← map_pow,hexp,map_one]

/-- Reindex the actual pair labels so that a large rank-five top and kernel
are one of the three checked pairs on the original source group. -/
theorem large_top_rank_five_model_dispatch
    (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U)
    (hexp : ∀ a : Abelianization U, a^2 = 1) (hlarge : 32 < Nat.card F.blockPerm.range) :
    ∃ (p : Perm (Fin 8)) (H : Subgroup Element) (m : Mask) (k : Fin 15),
      let D := F.relabelBlocks p
      let K := D.normalSpace D.blockKernel le_rfl
      let R := binaryAugmentation D.blockPerm.range K
      D.blockPerm.range = H.map elementPermutation ∧ IndexTwoCensus.members H = maskRow m ∧
      ExtraspecialBlock.finBlock ≤ D.blockPerm.range ∧ 32 < Nat.card D.blockPerm.range ∧
      RankFivePair m k ∧ Nat.card K = 4 * Nat.card R ∧
      (∀ v : BitVec 8, vector v ∈ K ↔ inMask (moduleMask k) v = true) ∧
      (∀ v : BitVec 8, vector v ∈ R ↔ inMask (augmentationMask k) v = true) := by
  have hTop := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨p,H,m,hHp,hm,hrow,hE⟩ := large_top_mask_dispatch F.blockPerm.range hTop hlarge
    (F.top_abelianization_pow_two_of_pow_two hexp)
  let D := F.relabelBlocks p
  let : IsPretransitive D.blockPerm.range (Fin 8) := (F.isPretransitive_reindex_iff p).mpr inferInstance
  have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
    ext q i
    rfl
  have hreindex : D.blockPerm.range = F.blockPerm.range.map (MulAut.conj p).toMonoidHom := by
    change (F.reindex p).blockPerm.range = _
    rw [F.reindex_range_blockPerm p,hconj]
  have hH : D.blockPerm.range = H.map elementPermutation := hreindex.trans hHp
  have hlargeD : 32 < Nat.card D.blockPerm.range := by
    have he : Nat.card F.blockPerm.range = Nat.card (F.blockPerm.range.map (MulAut.conj p).toMonoidHom) :=
      Nat.card_congr ((MulAut.conj p).subgroupMap F.blockPerm.range).toEquiv
    rw [hreindex,← he]
    exact hlarge
  obtain ⟨k,hpair,hcard,hK,hR⟩ := D.large_top_rank_five_kernel_profile
    hU hrank hlargeD H m hH hm (by simpa [largeTopMasks] using hrow) (hH.symm ▸ hE)
  exact ⟨p,H,m,k,hH,hm,hH.symm ▸ hE,hlargeD,hpair,hcard,hK,hR⟩

end Erdos1162.CyclicBlockCoordinates
