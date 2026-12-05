module

public import Erdos1162.BinaryKernelAugmentation
public import Erdos1162.CyclicBlockCoordinateChange
import Mathlib.Tactic

/-!
# Reorientation of binary pair frames and zero-offset lifts

Defines the fibre shift adding an assigned bit on each pair (`binaryFibreShift`) and the reoriented
coordinates (`reorient`), which keep the block permutation, add `a i + a (F.blockPerm u i)` to the
displacement of `u` at `i` (`offset_reorient`) and preserve flip spaces (`normalSpace_reorient`).
Defines the subgroup of top permutations with a zero-offset lift (`zeroLiftTop`), shows that a lift
whose offset lies in the kernel flip space gives one, and that such lifts of a generating family
give `zeroLiftTop = ⊤` (`zeroLiftTop_eq_top_of_lifts`).
-/

@[expose] public section

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- Translate the second coordinate by the bit assigned to its pair. -/
def binaryFibreShift (a : I → ZMod 2) : Perm (I × ZMod 2) :=
  Equiv.prodShear (Equiv.refl I) fun i => Equiv.addRight (a i)

/-- A fibre shift keeps the pair index and adds its assigned bit to the second coordinate. -/
@[simp] theorem binaryFibreShift_apply (a : I → ZMod 2) (q : I × ZMod 2) :
    binaryFibreShift a q = (q.1, q.2 + a q.1) :=
  rfl

/-- A binary fibre shift is its own inverse. -/
@[simp] theorem binaryFibreShift_symm (a : I → ZMod 2) :
    (binaryFibreShift a).symm = binaryFibreShift a := by
  ext q : 1
  apply (binaryFibreShift a).injective
  rw [Equiv.apply_symm_apply, binaryFibreShift_apply, binaryFibreShift_apply]
  change q = (q.1, q.2 + a q.1 + a q.1)
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Composing two fibre shifts adds their assigned bits pointwise. -/
theorem binaryFibreShift_mul (a b : I → ZMod 2) :
    binaryFibreShift a * binaryFibreShift b = binaryFibreShift (a + b) := by
  ext q : 1
  change (q.1, q.2 + b q.1 + a q.1) = (q.1, q.2 + (a q.1 + b q.1))
  rw [add_right_comm, add_assoc]

theorem add_cancel_binary (x a : ZMod 2) : x+a+a=x := by
  revert x a
  decide +kernel

theorem reorient_action (a : I → ZMod 2) (u : U) (q : I × ZMod 2) :
    ((binaryFibreShift a).trans F.coordinateEquiv).symm ((u : Perm X) (((binaryFibreShift a).trans F.coordinateEquiv) q)) =
      (F.blockPerm u q.1,q.2+(F.displacement u q.1+a q.1+a (F.blockPerm u q.1))) := by
  change (binaryFibreShift a).symm (F.coordinateEquiv.symm ((u : Perm X) (F.coordinateEquiv (q.1,q.2+a q.1)))) = _
  rw [binaryFibreShift_symm,F.apply_coordinateEquiv,F.coordinateEquiv.symm_apply_apply]
  apply Prod.ext
  · rfl
  · change q.2 + a q.1 + F.displacement u q.1 + a (F.blockPerm u q.1) = _
    abel_nf

/-- Change the zero coordinate on each original pair by its indicated bit. -/
def reorient (a : I → ZMod 2) : CyclicBlockCoordinates U 2 I :=
  F.moveBasePoints a

@[simp] theorem top_reorient (a : I → ZMod 2) : (F.reorient a).blockPerm = F.blockPerm :=
  F.moveBasePoints_blockPerm a

/-- Reorientation adds the difference between the old and new zero coordinates. -/
theorem offset_reorient (a : I → ZMod 2) (u : U) (i : I) :
    (F.reorient a).displacement u i = F.displacement u i + a i + a (F.blockPerm u i) := by
  exact (F.moveBasePoints_displacement a u i).trans (CharTwo.sub_eq_add _ _)

/-- A change of orientation preserves the actual flip space. -/
theorem normalSpace_reorient (a : I → ZMod 2) (B : Subgroup U) (hB : B ≤ F.blockKernel) :
    (F.reorient a).normalSpace B ((F.moveBasePoints_blockKernel a).symm ▸ hB) =
      F.normalSpace B hB := by
  ext v
  change (∃ k : B, (F.reorient a).displacement k.val = v) ↔
    (∃ k : B, F.displacement k.val = v)
  exact exists_congr fun k => by
    rw [show (F.reorient a).displacement k.val = F.displacement k.val from
      F.moveBasePoints_displacement_of_mem_blockKernel a (hB k.property)]

theorem offset_one : F.displacement 1 = 0 :=
  F.displacement_one

/-- The actual top permutations admitting an original zero-offset lift form a subgroup. -/
def zeroLiftTop : Subgroup F.blockPerm.range where
  carrier := {t | ∃ u : U, F.blockPerm.rangeRestrict u = t ∧ F.displacement u = 0}
  one_mem' := ⟨1,map_one _,F.offset_one⟩
  mul_mem' := by
    rintro s t ⟨u,hu,hu0⟩ ⟨v,hv,hv0⟩
    refine ⟨u*v,by rw [map_mul,hu,hv],?_⟩
    funext i
    rw [F.displacement_mul,hu0,hv0]
    rfl
  inv_mem' := by
    rintro t ⟨u,hu,hu0⟩
    refine ⟨u⁻¹,by rw [map_inv,hu],?_⟩
    funext i
    have h := F.displacement_mul u u⁻¹ i
    rw [mul_inv_cancel,F.offset_one,hu0] at h
    simpa only [Pi.zero_apply,zero_add,add_zero] using h.symm

/-- If the offset of a lift belongs to the actual flip space, the same actor
has a zero-offset original lift. -/
theorem lift_mem_zeroLiftTop (u : U) (hu : F.displacement u ∈ F.normalSpace F.blockKernel le_rfl) :
    F.blockPerm.rangeRestrict u ∈ F.zeroLiftTop := by
  change ∃ k : F.blockKernel, F.displacement k = F.displacement u at hu
  obtain ⟨k,hk⟩ := hu
  have ht : F.blockPerm.rangeRestrict k = 1 := by
    apply Subtype.ext
    exact k.property
  refine ⟨u*k,by rw [map_mul,ht,mul_one],?_⟩
  funext i
  rw [F.displacement_mul]
  have ht' : F.blockPerm k = 1 := k.property
  have he : F.displacement k = F.displacement u := hk
  rw [he,ht']
  change F.displacement u i + F.displacement u i = 0
  simpa only [zero_add] using add_cancel_binary 0 (F.displacement u i)

/-- It suffices to find zero-offset lifts for a generating family of the actual top. -/
theorem zeroLiftTop_eq_top_of_lifts {J : Type*} (u : J → U)
    (hgen : Subgroup.closure (Set.range fun i => F.blockPerm.rangeRestrict (u i)) = ⊤)
    (hoff : ∀ i, F.displacement (u i) ∈ F.normalSpace F.blockKernel le_rfl) : F.zeroLiftTop = ⊤ := by
  apply top_unique
  rw [← hgen,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact F.lift_mem_zeroLiftTop (u i) (hoff i)

end Erdos1162.CyclicBlockCoordinates
