module

public import Erdos1162.ElementaryDegreeSixteenProfiles
public import Erdos1162.ElementaryEightAugmentationChart
import Mathlib.Tactic

/-!
# Full flip kernels over an elementary eight-block top

For a group permuting eight pairs transitively, if the flip space of the pair kernel is everything,
one coordinate flip normally generates the kernel (`normalGen_le_one_of_full_eight_kernel`). A
`2`-group on sixteen points with such a full flip kernel and elementary abelian top has generator
rank at most four (`rank_le_four_of_full_regular_eight_kernel`).
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

/-- One coordinate flip normally generates a full pair kernel with transitive top. -/
theorem normalGen_le_one_of_full_eight_kernel
    (hfull : F.normalSpace F.blockKernel le_rfl = ⊤) :
    normalGenerationNumber F.blockKernel ≤ 1 := by
  apply F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
  let seed : Fin 1 → F.normalSpace F.blockKernel le_rfl :=
    fun _ => ⟨Pi.single (0 : Fin 8) 1,by rw [hfull]; exact Submodule.mem_top⟩
  let S := Submodule.span (ZMod 2)
    (Set.range fun p : F.blockPerm.range × Fin 1 => shift p.1 (seed p.2).val)
  refine ⟨seed,?_⟩
  change S = F.normalSpace F.blockKernel le_rfl
  rw [hfull]
  apply top_unique
  have hb (i : Fin 8) : (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) ∈ S := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq F.blockPerm.range (0 : Fin 8) i
    apply Submodule.subset_span
    refine ⟨⟨g,0⟩,?_⟩
    funext j
    simp only [seed,shift_apply,Pi.single_apply,inv_smul_eq_iff,hg]
  intro v _
  rw [← LinearMap.sum_single_apply (φ := fun _ : Fin 8 => ZMod 2) v]
  apply Submodule.sum_mem
  intro i _
  simpa only [← Pi.single_smul',smul_eq_mul,mul_one] using S.smul_mem (v i) (hb i)

/-- A sixteen-point source with full flip kernel and regular elementary top has rank at most four. -/
theorem rank_le_four_of_full_regular_eight_kernel [Finite X]
    (e : Fin 8 ≃ BitVec 3) (hU : IsPGroup 2 U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (hfull : (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap = ⊤) :
    Group.rank U ≤ 4 := by
  let E := elementaryEightLabelMap e
  have hfull' : F.normalSpace F.blockKernel le_rfl = ⊤ := by
    apply Submodule.map_injective_of_injective (f := E.toLinearMap) E.injective
    rw [hfull,Submodule.map_top,LinearMap.range_eq_top_of_surjective _ E.surjective]
  let : Group.IsNilpotent U := hU.isNilpotent
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hk : normalGenerationNumber f.ker ≤ 1 := by
    change normalGenerationNumber F.blockPerm.rangeRestrict.ker ≤ 1
    rw [F.blockPerm.ker_rangeRestrict]
    exact F.normalGen_le_one_of_full_eight_kernel hfull'
  have ht : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ 3 := by
    apply normalGen_le_of_binary_card_le_pow (hU.of_surjective f hf)
    rw [Subgroup.card_top,F.card_top_eq_eight_of_elementary hsq]
    decide
  have h := normalGenerationNumber_le_add_of_le f hf (⊤ : Subgroup U) (a := 1) (b := 3)
    (by rwa [top_inf_eq])
    (by rwa [Subgroup.map_top_of_surjective f hf])
  rwa [normalGenerationNumber_top_eq_rank] at h

/-- info: 'Erdos1162.CyclicBlockCoordinates.rank_le_four_of_full_regular_eight_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_le_four_of_full_regular_eight_kernel

end Erdos1162.CyclicBlockCoordinates
