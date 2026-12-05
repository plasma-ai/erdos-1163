module

public import Erdos1162.BinaryKernelThreeOrbitWitnesses
import Mathlib.Tactic

/-!
# Extra generator from square-trivial top lifts

Let `U` be a 2-group with pair kernel `K`, and let `N` be a normal subgroup of index two containing
`K`. Suppose there are elements of `U` whose images generate the block top and whose squares in `U`
all belong to the relative Burnside denominator of `K`. Then
`normalGenerationNumber N + 1 ≤ Group.rank U` (`normalGen_succ_le_rank_of_index_two_top_lifts`).
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- If the actual pair kernel lies in an index-two normal, square-trivial
lifts of a generating family of the actual top force one extra generator. -/
theorem normalGen_succ_le_rank_of_index_two_top_lifts
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] (hKN : F.blockKernel ≤ N) (hIndex : N.index = 2)
    {J : Type*} (u : J → U)
    (hGen : Subgroup.closure (Set.range fun j => F.blockPerm.rangeRestrict (u j)) = ⊤)
    (hSq : ∀ j, (u j)^2 ∈ relativeBurnsideDenominator F.blockKernel) : normalGenerationNumber N + 1 ≤ Group.rank U := by
  have hOut : ∃ j, u j ∉ N := by
    by_contra! hAll
    have hTop : N.map F.blockPerm.rangeRestrict = ⊤ := by
      apply top_unique
      rw [← hGen,Subgroup.closure_le]
      rintro _ ⟨j,rfl⟩
      exact ⟨u j,hAll j,rfl⟩
    have hI : (N.map F.blockPerm.rangeRestrict).index = N.index :=
      N.index_map_eq F.blockPerm.rangeRestrict_surjective (by simpa only [MonoidHom.ker_rangeRestrict] using hKN)
    rw [hTop,Subgroup.index_top,hIndex] at hI
    omega
  obtain ⟨j,hj⟩ := hOut
  exact normalGen_succ_le_rank_of_index_two hU N hIndex hj
    (relativeBurnsideDenominator_mono hKN (hSq j))

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGen_succ_le_rank_of_index_two_top_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_succ_le_rank_of_index_two_top_lifts

end Erdos1162.CyclicBlockCoordinates
