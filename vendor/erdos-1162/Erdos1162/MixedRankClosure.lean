module

public import Erdos1162.AlternatingBlockRankIncrement
public import Erdos1162.MixedBlockComparison
public import Erdos1162.SparseTransitiveCensusClosure

/-!
# Large-orbit recurrence from bounded commutative layers

`mixed_block_rank_increment_of_commutative_layers` derives `MixedBlockRankIncrement q` for the
sparse and natural alternating layers from `BoundedCommutativeWreathRankIncrement`, whenever
`BlockOrderLogSublinear q`. Assuming `BoundedCommutativeWreathRankIncrement` and
`BoundedFibreWreathComparison`,
`large_transitive_recurrence_of_bounded_commutative_and_fibre_comparison` then finds `W` such that,
for all large `n`, the family ratio of subgroups with a transitive orbit of size between `W` and `n`
is at most `3·2^(-n/256)/n` times the sum of all ratios in smaller degrees.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- The sparse and natural alternating layers have a common rank-increment
bound once the bounded commutative layers are controlled. -/
theorem mixed_block_rank_increment_of_commutative_layers
    (hComm : BoundedCommutativeWreathRankIncrement) {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) : MixedBlockRankIncrement q := by
  unfold MixedBlockRankIncrement
  intro ε hε
  have hOrder : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℕ in atTop, (q r:ℝ) ≤ δ*r := by
    intro δ hδ
    filter_upwards [hq δ hδ] with r hr
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)])).trans hr
  filter_upwards [sparse_block_order_rank_increment q hOrder
    (bounded_original_block_rank_increment_of_commutative_layers hComm) ε hε,
    natural_alternating_block_rank_increment_of_commutative_layers hComm ε hε] with w hs ha
  intro U ht x B hB hBudget
  rcases hBudget with h | ⟨hr,hAlt⟩
  · have hc : Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(q (Nat.card B)) :=
      hB.card_finBaseGroup.symm.trans_le h
    exact hs U ht x B hB hc
  · exact ha U hB hr hAlt

/-- The unrestricted large-orbit row now requires only the bounded
commutative rank increment and bounded-fibre wreath comparison. -/
theorem large_transitive_recurrence_of_bounded_commutative_and_fibre_comparison
    (hComm : BoundedCommutativeWreathRankIncrement)
    (hBounded : BoundedFibreWreathComparison) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply large_transitive_recurrence_of_mixed_rank_and_comparison
    (fun _ hq => mixed_block_rank_increment_of_commutative_layers hComm hq)
  intro q hq P hRank
  exact mixed_block_comparison_of_bounded_fibres hq
    (mixed_block_rank_increment_of_commutative_layers hComm hq) hRank hBounded

end Erdos1162

/-- info: 'Erdos1162.large_transitive_recurrence_of_bounded_commutative_and_fibre_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_transitive_recurrence_of_bounded_commutative_and_fibre_comparison
