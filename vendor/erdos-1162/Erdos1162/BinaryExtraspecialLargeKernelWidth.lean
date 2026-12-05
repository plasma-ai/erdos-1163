module

public import Erdos1162.BinaryExtraspecialModuleSeeds
public import Erdos1162.BinaryExtraspecialPairProducts
public import Erdos1162.BinaryOneExtraSeed
public import Erdos1162.RelativeBurnsideExact

/-!
# Three seeds over the extraspecial top with a large kernel

Let a 2-group `U` act on points `X` in eight pair blocks with top `ExtraspecialBlock.finBlock`. If
the pair kernel has normal generation number two and order greater than eight,
`generated_three_of_large_extraspecial_top_kernel` shows that every `U`-stable subspace of
`X → ZMod 2` is spanned by the `U`-translates of at most three vectors.
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBinaryModule ExtraspecialBlock

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- If the actual top is extraspecial and the rank-two flip kernel has order
greater than eight, three seeds generate every stable space on the original points. -/
theorem generated_three_of_large_extraspecial_top_kernel
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = finBlock)
    (hrank : normalGenerationNumber F.blockKernel = 2) (hlarge : 8 < Nat.card F.blockKernel)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) :
    Generated U M 3 := by
  let K := F.normalSpace F.blockKernel le_rfl
  let S := F.pairSumLayer M
  let L := F.pairConstantLayer M
  let P := Submodule.span (ZMod 2) (F.pairProducts M)
  have hK : Stable finBlock K := by
    rw [← htop]
    exact F.normalSpace_stable F.blockKernel le_rfl
  have hS : Stable finBlock S := by
    rw [← htop]
    exact F.pairSumLayer_stable hM
  have hL : Stable finBlock L := by
    rw [← htop]
    exact F.pairConstantLayer_stable hM
  rcases generated_one_or_head_two S hS with hs | hs
  · have hs' : Generated F.blockPerm.range S 1 := htop ▸ hs
    have hl' : Generated F.blockPerm.range L 2 := htop ▸ generated_two L hL
    exact F.generated_of_pair_layers M hM hs' hl'
  · have hKhead : Nat.card K = 4 * Nat.card (binaryAugmentation finBlock K) := by
      let D := relativeBurnsideDenominator F.blockKernel
      have hDker : D ≤ F.blockKernel := relativeBurnsideDenominator_le F.blockKernel
      have hA : F.normalSpace D hDker = binaryAugmentation finBlock K := by
        rw [← htop]
        exact F.normalSpace_relativeDenominator_eq_augmentation F.blockKernel le_rfl
      change Nat.card (F.normalSpace F.blockKernel le_rfl) = _
      rw [← hA,F.card_normalSpace_eq,F.card_normalSpace_eq]
      have h := D.relIndex_mul_card (K := F.blockKernel)
      rw [inf_eq_left.mpr hDker] at h
      change (relativeBurnsideDenominator F.blockKernel).relIndex F.blockKernel * Nat.card D =
        Nat.card F.blockKernel at h
      rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hrank] at h
      exact h.symm
    have hlarge' : 8 < Nat.card K := by
      change 8 < Nat.card (F.normalSpace F.blockKernel le_rfl)
      rwa [F.card_normalSpace_eq]
    have hp : ∀ k ∈ K, ∀ s ∈ S, k*s ∈ P := by
      intro k hk s hsm
      exact Submodule.subset_span ⟨k,hk,s,hsm,rfl⟩
    have hspan := sup_span_word_one_eq_top_of_large_head_two K S P hK hS hKhead hs hlarge' hp
    have hs' : Generated F.blockPerm.range S 2 := htop ▸ generated_two S hS
    exact F.generated_of_pair_layers_with_products M hM hs'
      (exists_one_seed_of_span_sup_singleton_eq_top (K := F.blockPerm.range) hspan)

/-- info: 'Erdos1162.CyclicBlockCoordinates.generated_three_of_large_extraspecial_top_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generated_three_of_large_extraspecial_top_kernel

end Erdos1162.CyclicBlockCoordinates
