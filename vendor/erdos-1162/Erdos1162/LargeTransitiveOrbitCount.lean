module

public import Erdos1162.BoundedCommutativeWreathOrbitStep
public import Erdos1162.BoundedFibreWreathOrbitComparison
public import Erdos1162.BoundedCoarseCountFromBinaryWords
public import Erdos1162.BoundedWreathCapacities
public import Erdos1162.MixedRankClosure
public import Erdos1162.OrdinaryCoarseBootstrap

/-!
# Recurrence for all large transitive orbits

For some cutoff `W` and all large `n`, `large_transitive_orbit_recurrence` bounds the family ratio
of subgroups with a transitive orbit of size in `[W,n]` by `3·2^{-n/256}/n` times the sum of earlier
total ratios. Assuming that for every `T` there is an `A ≥ 0` satisfying
`CanonicalBinaryFixedWordBound T A`, `ordinary_coarse_count_of_canonical_binary_words` gives
`|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` for every `δ > 0` and all sufficiently large `n`.
-/

public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- All sufficiently large transitive orbits admit the forward count on
their original labels, with the same benchmark in both ambient parities. -/
theorem large_transitive_orbit_recurrence :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  large_transitive_recurrence_of_bounded_commutative_and_fibre_comparison
    bounded_commutative_wreath_rank_increment
    (bounded_fibre_wreath_comparison_of_commutative_steps
      (bounded_commutative_wreath_orbit_step_of_induced induced_uniform_eventually_small))

/-- The ordinary coarse subgroup count on every degree now reduces to
the fixed-list binary estimate. -/
theorem ordinary_coarse_count_of_canonical_binary_words
    (hword : ∀ T : ℕ, ∃ A : ℝ, 0 ≤ A ∧ CanonicalBinaryFixedWordBound T A)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  obtain ⟨W,hW⟩ := large_transitive_orbit_recurrence
  exact ordinary_coarse_count_of_large_orbit_row W 3 (by norm_num) hW
    (bounded_coarse_count_of_canonical_binary_words W (hword W)) δ hδ

end Erdos1162

/-- info: 'Erdos1162.large_transitive_orbit_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_transitive_orbit_recurrence

/-- info: 'Erdos1162.ordinary_coarse_count_of_canonical_binary_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ordinary_coarse_count_of_canonical_binary_words
