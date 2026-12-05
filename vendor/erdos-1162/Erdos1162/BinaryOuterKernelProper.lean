module

public import Erdos1162.BlockKernelNormalGeneration
public import Erdos1162.BinaryKernelAugmentation
import Mathlib.Tactic

/-!
# Order bound for a pair kernel needing two normal generators

For pair coordinates of `U` on sixteen transitive blocks, if the block kernel needs at least two
ambient normal generators then its flip space is a proper submodule of the sixteen-dimensional
permutation module, so the kernel has order at most `32768`
(`pair_kernel_card_le_32768_of_normal_rank_two`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

/-- A flip kernel of normal rank at least two is a proper submodule of the
sixteen-dimensional permutation module. -/
theorem pair_kernel_card_le_32768_of_normal_rank_two (hhead : 2 ≤ normalGenerationNumber F.blockKernel) :
    Nat.card F.blockKernel ≤ 32768 := by
  let W := F.normalSpace F.blockKernel le_rfl
  have hProper : W ≠ ⊤ := by
    intro hW
    apply (by omega : ¬ normalGenerationNumber F.blockKernel ≤ 1)
    apply F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
    change Generated F.blockPerm.range W 1
    rw [hW]
    let s : Fin 1 → (⊤ : Submodule (ZMod 2) (Fin 16 → ZMod 2)) :=
      fun _ => ⟨Pi.single 0 1,Submodule.mem_top⟩
    refine ⟨s,top_unique ?_⟩
    intro v _
    have hSingle (i : Fin 16) : Pi.single i 1 ∈ Submodule.span (ZMod 2)
        (Set.range fun gi : F.blockPerm.range × Fin 1 => shift gi.1 (s gi.2).val) := by
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq F.blockPerm.range (0 : Fin 16) i
      have ht : (g : Perm (Fin 16)) 0 = i := hg
      apply Submodule.subset_span
      refine ⟨(g,0),?_⟩
      funext j
      change (Pi.single 0 1 : Fin 16 → ZMod 2) (g.val.symm j) = (Pi.single i 1 : Fin 16 → ZMod 2) j
      by_cases hj : j = i
      · subst j
        rw [←ht]
        simp only [Equiv.symm_apply_apply,Pi.single_eq_same]
      · have hInv : g.val.symm j ≠ 0 := by
          intro he
          apply hj
          exact (g.val.apply_symm_apply j).symm.trans ((congrArg g.val he).trans ht)
        simp [Pi.single,hj,hInv]
    have hv : (∑ i, v i • (Pi.single i 1 : Fin 16 → ZMod 2)) = v := by
      simp only [←Pi.single_smul',smul_eq_mul,mul_one,Finset.univ_sum_single]
    rw [←hv]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hSingle i))
  have hd : Module.finrank (ZMod 2) W ≤ 15 := by
    have h := W.finrank_le
    rw [Module.finrank_pi,Fintype.card_fin] at h
    by_contra! he
    apply hProper
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  rw [←F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hd

end Erdos1162.CyclicBlockCoordinates
