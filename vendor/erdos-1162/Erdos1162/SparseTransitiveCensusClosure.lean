module

public import Erdos1162.CombinedTransitiveCensus
public import Erdos1162.SparseBlockBudgetCensus

/-!
# Closing the sparse transitive census

For log-sublinear `q`, `UniformPrimitiveOrderBudget q` and `MixedBlockRankIncrement q` imply
sublinear rank for all labelled transitive groups, yielding `SparseTransitiveCensusStep q`. Suppose
every log-sublinear `q` satisfies `MixedBlockRankIncrement q` and every transitive family `P` of
sublinear rank satisfies `LargeTransitiveComparisonFor (MixedBlockTop q P)` for that `q`. Then
`large_transitive_recurrence_of_mixed_rank_and_comparison` gives a cutoff `W` such that, for all
large `n`, the family ratio for subgroups with an orbit of width in `[W,n]` is at most
`3 · 2^(-n/256) / n` times the sum of the total ratios below `n`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- Covering all original transitive actions by the mixed tower transfers
its sublinear rank bound to the entire labelled transitive family. -/
theorem all_transitive_sublinear_rank_of_mixed_increment {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) (hu : UniformPrimitiveOrderBudget q)
    (hlocal : MixedBlockRankIncrement q) :
    TransitiveFamilySublinearRank (fun _ _ => True) := by
  intro ε hε
  filter_upwards [deep_mixed_block_sublinear_rank hlocal
    (primitive_budget_terminal_sublinear_rank hq) ε hε] with w hw
  intro U ht _
  exact hw U ht (deep_mixed_block_of_uniform_primitive hu w U ht)

/-- Once all labelled transitive groups have sublinear rank, the verified
relative wreath census gives the sparse smaller-degree step. -/
theorem sparse_transitive_census_step_of_sublinear_rank {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) (hr : TransitiveFamilySublinearRank (fun _ _ => True)) :
    SparseTransitiveCensusStep q := by
  intro ε hε
  let F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop := fun _ _ => True
  have hSource : TransitiveFamilySublinearRank (SparseBlockBudgetTop q F) := by
    intro a ha
    filter_upwards [hr a ha] with w hw
    exact fun U hU _ => hw U hU trivial
  filter_upwards [sparse_block_budget_top_count_step hq hSource hr (2*ε) (by positivity)] with w hw
  intro T hT ht
  have htop (s : ℕ) (hs : s ≤ w/2) :
      (Nat.card {U : Subgroup (Perm (Fin s)) // IsPretransitive U (Fin s) ∧ F s U}:ℝ) ≤ T := by
    let e : {U : Subgroup (Perm (Fin s)) // IsPretransitive U (Fin s) ∧ F s U} ≃
        transitiveSubgroups s :=
      Equiv.subtypeEquivRight fun _ => (and_iff_left trivial).trans mem_transitiveSubgroups.symm
    rw [Nat.card_congr e]
    exact ht s hs
  let e : {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ SparseBlockBudgetTop q F w U} ≃
      {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val} :=
    { toFun := fun U => ⟨⟨U.val,U.property.1⟩,by
        obtain ⟨ht,x,B,hB,hOrder,_⟩ := U.property.2
        exact ⟨ht,x,B,hB,hOrder⟩⟩
      invFun := fun U => ⟨U.val.val,U.val.property,by
        obtain ⟨ht,x,B,hB,hOrder⟩ := U.property
        exact ⟨ht,x,B,hB,hOrder,trivial⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  have h := hw T hT htop
  rw [show 2*ε*(w:ℝ)^2/2 = ε*(w:ℝ)^2 by ring] at h
  exact h

/-- The two remaining mixed block inputs, rank increment and half-width
comparison, suffice for the unrestricted large-orbit row. -/
theorem large_transitive_recurrence_of_mixed_rank_and_comparison
    (hlocal : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → MixedBlockRankIncrement q)
    (hcomparison : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q →
      ∀ P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop,
        TransitiveFamilySublinearRank P → LargeTransitiveComparisonFor (MixedBlockTop q P)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨q,hq,hu⟩ := uniform_primitive_order_budget
  have hr := all_transitive_sublinear_rank_of_mixed_increment hq hu (hlocal q hq)
  exact large_transitive_recurrence_of_combined_census
    (fun _ h => sparse_transitive_census_step_of_sublinear_rank h hr) hlocal hcomparison

end Erdos1162

/-- info: 'Erdos1162.large_transitive_recurrence_of_mixed_rank_and_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_transitive_recurrence_of_mixed_rank_and_comparison
