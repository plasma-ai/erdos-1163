module

public import Erdos1162.RegularRankSixOrder128Orientation
public import Erdos1162.BinaryPairFrameReorientation

/-!
# Zero-lift orientation in the order-128 regular case

For a 2-group `U` of order `128` and rank at least six with pair coordinates on eight transitive
blocks and an elementary abelian top, some reorientation of the frame has zero-offset lifts for the
whole top (`exists_zeroLiftTop_reorient_of_regular_j2`).
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

/-- In the order-128 regular rank-six case, the actual eight-pair frame has
an orientation with original zero-offset lifts for the whole top. -/
theorem exists_zeroLiftTop_reorient_of_regular_j2 {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
    [IsPretransitive F.blockPerm.range (Fin 8)] (hU : IsPGroup 2 U)
    (hrank : 6 ≤ Group.rank U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (horder : Nat.card U = 128) :
    ∃ a : Fin 8 → ZMod 2, (F.reorient a).zeroLiftTop = ⊤ := by
  obtain ⟨_,_,u,a,_,_,_,_,hgen,ha⟩ :=
    F.exists_source_orientation_of_regular_rank_six_order128 hU hrank hsq horder
  let E := F.reorient a
  have hker : E.blockKernel = F.blockKernel := F.moveBasePoints_blockKernel a
  have hspace : E.normalSpace E.blockKernel le_rfl = F.normalSpace F.blockKernel le_rfl := by
    simpa only [hker] using F.normalSpace_reorient a F.blockKernel le_rfl
  refine ⟨a,E.zeroLiftTop_eq_top_of_lifts u ?_ ?_⟩
  · apply Subgroup.map_injective E.blockPerm.range.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top,Subgroup.range_subtype,← Set.range_comp']
    change Subgroup.closure (Set.range fun i => E.blockPerm (u i)) = E.blockPerm.range
    rwa [show E.blockPerm = F.blockPerm from F.top_reorient a]
  · intro i
    rw [hspace]
    have hoff : (F.reorient a).displacement (u i) = F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a := by
      funext j
      rw [F.offset_reorient]
      exact add_right_comm _ _ _
    rw [hoff]
    exact ha i

/-- info: 'Erdos1162.CyclicBlockCoordinates.exists_zeroLiftTop_reorient_of_regular_j2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_zeroLiftTop_reorient_of_regular_j2

end Erdos1162.CyclicBlockCoordinates
