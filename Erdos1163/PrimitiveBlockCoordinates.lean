module

public import Erdos1162.MinimalBlock

/-!
# Block kernel coordinates for imprimitive actions

For a faithful transitive action with a minimal block `B`, restricting the wreath embedding to the
kernel of the action on blocks gives one homomorphism per block into the primitive group induced on
`B` by its stabilizer. These maps are jointly injective and each image is normal in that fibre group
(`exists_block_kernel_coordinate_homs`).
-/

@[expose] public section

open Erdos1162 MulAction
open scoped Pointwise

namespace Erdos1163

/-- Restricting the wreath embedding to the block kernel gives jointly
injective maps to the primitive fibre group. Each image is normal in the
fibre group because the coordinate map on the block stabilizer is onto. -/
theorem exists_block_kernel_coordinate_homs {A X : Type} [Group A] [MulAction A X]
    [IsPretransitive A X] [FaithfulSMul A X] {x₀ : X} {B : Set X}
    (hB : IsMinimalBlock A x₀ B) :
    ∃ f : blockSystem A B → (toPermHom A (blockSystem A B)).ker →*
        inducedGroup (stabilizer A B) B,
      Function.Injective (fun a i => f i a) ∧ ∀ i, (f i).range.Normal := by
  let S := hB.canonicalLabelling
  let g : Transversal A S.baseLabel := Classical.choice inferInstance
  let ρ := S.imprimitiveEmbedding g
  let K := (toPermHom A (blockSystem A B)).ker
  have hright {a : A} (ha : a ∈ K) : (ρ a).right = 1 :=
    Subtype.ext (MonoidHom.mem_ker.mp ha)
  have hle (i : blockSystem A B) : K ≤ WreathProduct.blockStabilizer ρ i := by
    intro a ha
    exact WreathProduct.mem_blockStabilizer.mpr (by rw [hright ha, one_smul])
  let f (i : blockSystem A B) :=
    (WreathProduct.blockCoordinate ρ i).comp (Subgroup.inclusion (hle i))
  refine ⟨f, ?_, ?_⟩
  · intro a c hac
    apply Subtype.ext
    apply S.imprimitiveEmbedding_injective g
    exact WreathProduct.ext (congrFun hac) ((hright a.property).trans (hright c.property).symm)
  · intro i
    let ι := Subgroup.inclusion (hle i)
    let π := WreathProduct.blockCoordinate ρ i
    have hrange : ι.range = K.subgroupOf (WreathProduct.blockStabilizer ρ i) := by
      ext a
      constructor
      · rintro ⟨k, rfl⟩
        exact k.property
      · intro ha
        exact ⟨⟨a, ha⟩, rfl⟩
    change (π.comp ι).range.Normal
    rw [MonoidHom.range_comp, hrange]
    exact (inferInstance : (K.subgroupOf (WreathProduct.blockStabilizer ρ i)).Normal).map π
      (S.surjectiveOnBlockStabilizers_imprimitiveEmbedding g i)

end Erdos1163
