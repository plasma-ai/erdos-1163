module

public import Erdos1162.BinaryPairFrameReorientation
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

/-!
# Zero-offset lifts of derived and central top elements

For binary pair coordinates whose kernel contains every even flip, every derived top element has a
lift with zero displacement (`exists_zeroOffset_derived_lift_of_even_kernel`). For a zero-offset
lift `l` of a central top element `z`, every commutator `[u, l]` lies in the block kernel, with
displacement a shift of `shift z⁻¹ d + d` for the displacement `d` of `u`
(`bits_commutator_zeroOffset_eq_shift_displacement`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private def offsetParity [Fintype I] : U →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (∑ i, F.displacement u i)
  map_one' := by
    apply Multiplicative.ofAdd.injective
    change (∑ i, F.displacement 1 i) = 0
    rw [F.offset_one]
    simp
  map_mul' u v := by
    apply Multiplicative.ofAdd.injective
    change (∑ i, F.displacement (u*v) i) = (∑ i, F.displacement u i) + (∑ i, F.displacement v i)
    simp only [F.displacement_mul, Finset.sum_add_distrib]
    rw [Fintype.sum_equiv (F.blockPerm v) (fun i => F.displacement u (F.blockPerm v i)) (F.displacement u)
      (fun _ => rfl), add_comm]

/-- If every even flip lies in the actual kernel, every derived top element
has an original lift with zero offset. -/
theorem exists_zeroOffset_derived_lift_of_even_kernel [Fintype I]
    (z : F.blockPerm.range) (hz : z ∈ commutator F.blockPerm.range)
    (hEven : ∀ v : I → ZMod 2, (∑ i, v i) = 0 → v ∈ F.normalSpace F.blockKernel le_rfl) :
    ∃ l : U, F.blockPerm l = z.val ∧ F.displacement l = 0 := by
  have hzmap : z ∈ (commutator U).map F.blockPerm.rangeRestrict := by
    rwa [map_commutator_of_surjective F.blockPerm.rangeRestrict_surjective]
  obtain ⟨u,hu,huz⟩ := hzmap
  have hparity : (∑ i, F.displacement u i) = 0 := by
    have hker := Abelianization.commutator_subset_ker F.offsetParity hu
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hker)
  obtain ⟨l,hl,hl0⟩ := F.lift_mem_zeroLiftTop u (hEven (F.displacement u) hparity)
  exact ⟨l,congrArg Subtype.val (hl.trans huz),hl0⟩

/-- A zero-offset lift of a central actor commutes modulo the actual kernel.
The resulting kernel offset is the shifted displacement of the other lift. -/
theorem bits_commutator_zeroOffset_eq_shift_displacement
    (z : F.blockPerm.range) (hz : z ∈ Subgroup.center F.blockPerm.range)
    (l : U) (hl : F.blockPerm l = z.val) (hl0 : F.displacement l = 0) (u : U) :
    ∃ k : F.blockKernel, k.val = ⁅u,l⁆ ∧
      F.displacement k = shift (F.blockPerm.rangeRestrict (l*u)) (shift z⁻¹ (F.displacement u) + F.displacement u) := by
  have hk : ⁅u,l⁆ ∈ F.blockKernel := by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,hl]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (F.blockPerm.rangeRestrict u))
  refine ⟨⟨⁅u,l⁆,hk⟩,rfl,?_⟩
  funext j
  let i := (F.blockPerm (l*u))⁻¹ j
  have hi : F.blockPerm (l*u) i = j := Equiv.apply_symm_apply (F.blockPerm (l*u)) j
  have hg : ⁅u,l⁆ * (l*u) = u*l := by rw [commutatorElement_def]; group
  have ho := F.displacement_mul (⁅u,l⁆) (l*u) i
  rw [hg,hi,F.displacement_mul u l,F.displacement_mul l u,hl0,hl] at ho
  simp only [Pi.zero_apply,zero_add,add_zero] at ho
  change F.displacement ⁅u,l⁆ j = F.displacement u (z.val i) + F.displacement u i
  calc
    F.displacement ⁅u,l⁆ j = (F.displacement u i + F.displacement ⁅u,l⁆ j) + F.displacement u i := by
      rw [add_comm (F.displacement u i) _,add_cancel_binary]
    _ = _ := by rw [← ho]

end Erdos1162.CyclicBlockCoordinates
