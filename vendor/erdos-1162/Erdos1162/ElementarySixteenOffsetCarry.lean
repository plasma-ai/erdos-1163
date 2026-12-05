module

public import Erdos1162.ElementarySixteenXorChart
import Mathlib.Tactic

/-!
# Offset carries over an elementary sixteen-block top

Choose labels `BitVec 4` on the sixteen pairs so that each element of the block top acts by XOR with
its label. If `u²` lies in the pair kernel, its relabelled displacement is the translation
difference of the displacement of `u` along the top label of `u` (`sixteen_bits_square_eq_delta`).
If `D` is normal in the whole group and contained in the pair kernel, then `[u,v] ∈ D` puts the
mixed displacement residue of `u,v` in the relabelled flip space of `D`
(`sixteen_mixed_delta_mem_of_commutator_mem`).
-/

public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ElementarySixteenMoment

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

variable (e : I ≃ BitVec 4) (c : F.blockPerm.range → BitVec 4)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)

include he in
private theorem sixteen_top_apply_symm_label (u : U) (i : BitVec 4) :
    F.blockPerm u (e.symm i) = e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i) := by
  apply e.injective
  change e ((F.blockPerm.rangeRestrict u) • e.symm i) = _
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

include he in
/-- The square of an involutive-top lift is its translation difference. -/
theorem sixteen_bits_square_eq_delta (u : U) (hu : u^2 ∈ F.blockKernel) :
    elementarySixteenLabelMap e (F.displacement (⟨u^2,hu⟩ : F.blockKernel)) =
      delta (c (F.blockPerm.rangeRestrict u)) (elementarySixteenLabelMap e (F.displacement u)) := by
  funext i
  change F.displacement (u^2) (e.symm i) =
    F.displacement u (e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i)) + F.displacement u (e.symm i)
  rw [pow_two,F.displacement_mul, F.sixteen_top_apply_symm_label e c he,add_comm]

private theorem sixteen_mixed_offset_eq_commutator (u v : U) (i : I) :
    (F.displacement u (F.blockPerm v i) + F.displacement u i) +
      (F.displacement v (F.blockPerm u i) + F.displacement v i) = F.displacement ⁅u,v⁆ (F.blockPerm (v*u) i) := by
  have hmul : ⁅u,v⁆*(v*u)=u*v := by
    rw [commutatorElement_def]
    group
  calc
    _ = F.displacement (u*v) i + F.displacement (v*u) i := by
      rw [F.displacement_mul u v,F.displacement_mul v u]
      ac_rfl
    _ = _ := by
      rw [← hmul,F.displacement_mul ⁅u,v⁆]
      exact (show ∀ a b : ZMod 2, a+b+a=b by decide +kernel) _ _

include he in
/-- For an actual pair-kernel normal subgroup, membership of the commutator
implies membership of the relabeled mixed residue in its stable flip space. -/
theorem sixteen_mixed_delta_mem_of_commutator_mem (D : Subgroup U) [D.Normal] (hD : D ≤ F.blockKernel)
    (u v : U) (hcomm : ⁅u,v⁆ ∈ D) :
    delta (c (F.blockPerm.rangeRestrict v)) (elementarySixteenLabelMap e (F.displacement u)) +
      delta (c (F.blockPerm.rangeRestrict u)) (elementarySixteenLabelMap e (F.displacement v)) ∈
        (F.normalSpace D hD).map (elementarySixteenLabelMap e).toLinearMap := by
  let k : F.blockKernel := ⟨⁅u,v⁆,hD hcomm⟩
  have hk : F.displacement k ∈ F.normalSpace D hD := ⟨⟨⁅u,v⁆,hcomm⟩,rfl⟩
  let t := (F.blockPerm.rangeRestrict (v*u))⁻¹
  refine Submodule.mem_map.mpr ⟨shift t (F.displacement k), F.normalSpace_stable D hD t _ hk,?_⟩
  funext i
  change F.displacement k (t⁻¹ • e.symm i) =
    (F.displacement u (e.symm (c (F.blockPerm.rangeRestrict v) ^^^ i)) + F.displacement u (e.symm i)) +
      (F.displacement v (e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i)) + F.displacement v (e.symm i))
  rw [← F.sixteen_top_apply_symm_label e c he v,← F.sixteen_top_apply_symm_label e c he u]
  change F.displacement k (((F.blockPerm.rangeRestrict (v*u))⁻¹)⁻¹ • e.symm i) = _
  rw [inv_inv]
  exact (F.sixteen_mixed_offset_eq_commutator u v (e.symm i)).symm

end Erdos1162.CyclicBlockCoordinates
