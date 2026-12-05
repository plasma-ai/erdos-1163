module

public import Erdos1162.AffineSixteenBlockDeletion
public import Erdos1162.BinaryFixedWordNormalF32
public import Erdos1162.GeneralLinearAlternatingIsomorphism

/-!
# Unconditional forward row for sixteen-point affine blocks

For every width cutoff `W`, `bounded_sixteen_affine_block_forward_row` gives a constant `K ≥ 0` for
subgroups inducing a transitive marked action of width below `W` with a sixteen-point affine minimal
block. Their family ratio in degree `n` is eventually at most `K 2^(-n/256)/n` times the sum of the
all-subgroup family ratios in degrees below `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- Every marked affine minimal block of size sixteen has a native forward
bound in both ambient parities. -/
theorem bounded_sixteen_affine_block_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSixteenAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  bounded_sixteen_affine_block_forward_row_of_eight_action W
    ⟨generalLinearGroupToPerm,generalLinearGroupToPerm_injective⟩ ordinary_coarse_count

end Erdos1162

/-- info: 'Erdos1162.bounded_sixteen_affine_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_sixteen_affine_block_forward_row
