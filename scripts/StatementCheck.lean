module

public import Erdos1163.DistinctOrderUpper
public import Erdos1163.DistinctOrderUpperShells
public import Erdos1163.DistinctOrderUpperUnconditional
public import Erdos1163.SimpleOrderBoundAlternating
public import Erdos1163.SubgroupOrderDecomposition
public import Solution

/-!
# Subgroup order statement checks

Expand the uniform sampling probabilities and restate the release bounds
using the raw set of subgroup orders. Check the conditional upper bound
from each structural input, including the expanded decomposition hypothesis.
Run with
`lake env lean scripts/StatementCheck.lean` after building the project.
-/

@[expose] public section

open Filter
open scoped Topology

namespace StatementCheck

/-- Expand uniform sampling for the parity-dependent set of prime factors. -/
theorem uniform_subgroup_prime_factors :
    Tendsto (fun n =>
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
        (Nat.card H).primeFactors = if n % 2 = 0 then {2} else {2, 3}} : ℝ) /
        Nat.card (Subgroup (Equiv.Perm (Fin n)))) atTop (𝓝 1) :=
  Erdos1163.uniform_subgroup_prime_factors

/-- Expand the uniform subgroup sampling probability in the release theorem. -/
theorem uniform_subgroup_order_total_variation :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ orders : Set ℕ,
      |(Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H ∈ orders} : ℝ) /
        Nat.card (Subgroup (Equiv.Perm (Fin n))) - Erdos1163.orderModelProbability n orders| < ε :=
  Erdos1163.uniform_subgroup_order_total_variation_model

/-- The conditional upper bound with the sampling set and both budgets written out. -/
theorem distinct_order_count_upper (B : ℕ)
    (hdecomp : ∀ n m : ℕ, m ∈ Set.range (fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H) →
      ∃ k R : ℕ, ∃ d : Fin k → ℕ, (∀ j, 2 ≤ d j) ∧ 0 < R ∧
        m = R * ∏ j, ((d j).factorial / 2) ∧ (∑ j, d j) ≤ B * n ∧
        (∑ p ∈ R.primeFactors, (p - 1) * R.factorization p) ≤ B * n) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      Real.log (Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H).ncard ≤
        C * Real.sqrt ((n : ℝ) / Real.log n) :=
  Erdos1163.distinct_order_count_upper_of_decomposition_proved B hdecomp

/-- The primitive bound on labelled permutation groups supplies the exact
decomposition hypothesis of the counting theorem. -/
theorem distinct_order_count_upper_of_primitive_weight {C : ℕ}
    (hweight : ∀ (d : ℕ) (G : Subgroup (Equiv.Perm (Fin d))), 2 ≤ d →
      MulAction.IsPreprimitive G (Fin d) → ¬ alternatingGroup (Fin d) ≤ G →
      Erdos1163.primeWeight (Nat.card G) ≤ C * d) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      Real.log (Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H).ncard ≤
        K * Real.sqrt ((n : ℝ) / Real.log n) :=
  Erdos1163.distinct_order_count_upper_of_decomposition_proved (2 * C + 24)
    (Erdos1163.subgroup_order_decomposition_of_primitive_weight
      (Erdos1163.primitivePrimeWeightBound_of_fin hweight))

/-- State the upper bound directly on the set of subgroup orders with only
the restricted fixed-point estimate as input. -/
theorem distinct_order_count_upper_of_fixed_points (hfixed : Erdos1163.RestrictedLargePrimeFixedPointBound.{0}) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      Real.log (Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H).ncard ≤
        K * Real.sqrt ((n : ℝ) / Real.log n) :=
  Erdos1163.distinct_order_count_upper_of_fixed_points hfixed

/-- Any admissible fixed-point coefficient gives the same upper bound. -/
theorem distinct_order_count_upper_of_fixed_points_at {F R : ℕ} (hF : 2 ≤ F) (hFR : F ≤ R ^ 2)
    (hfixed : Erdos1163.LargePrimeFixedPointBoundAt.{0} F R) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      Real.log (Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H).ncard ≤
        K * Real.sqrt ((n : ℝ) / Real.log n) :=
  Erdos1163.distinct_order_count_upper_of_fixed_points_at hF hFR hfixed

/-- The unconditional upper bound in `Solution.lean` uses the set of actual subgroup orders. -/
theorem distinct_order_count_upper_proved :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      Real.log (Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H).ncard ≤
        C * Real.sqrt ((n : ℝ) / Real.log n) :=
  Erdos1163.distinct_order_count_upper

/-- The explicit upper bound in `Solution.lean` uses the set of actual subgroup orders. -/
theorem distinct_order_count_upper_explicit :
    ∃ N : ℕ, ∀ n ≥ N,
      Real.log (Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H).ncard ≤
        125 * Real.sqrt ((n : ℝ) / Real.log n) :=
  Erdos1163.distinct_order_count_upper_explicit

/-- The explicit lower bound and matching upper bound, with the set of orders written out. -/
theorem distinct_order_count_two_sided_proved :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      (Real.log 2) ^ 2 / 4 * Real.sqrt ((n : ℝ) / Real.log n) ≤
        Real.log (Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H).ncard ∧
      Real.log (Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H).ncard ≤
        C * Real.sqrt ((n : ℝ) / Real.log n) :=
  Erdos1163.distinct_order_count_two_sided_proved

end StatementCheck

/-- info: 'StatementCheck.uniform_subgroup_prime_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.uniform_subgroup_prime_factors

/-- info: 'StatementCheck.uniform_subgroup_order_total_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.uniform_subgroup_order_total_variation

/-- info: 'StatementCheck.distinct_order_count_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.distinct_order_count_upper

/-- info: 'Erdos1163.subgroup_order_decomposition_of_primitive_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.subgroup_order_decomposition_of_primitive_weight

/-- info: 'StatementCheck.distinct_order_count_upper_of_primitive_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.distinct_order_count_upper_of_primitive_weight

/-- info: 'Erdos1163.distinct_order_count_upper_of_nonalternating_simple_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.distinct_order_count_upper_of_nonalternating_simple_order

/-- info: 'StatementCheck.distinct_order_count_upper_of_fixed_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.distinct_order_count_upper_of_fixed_points

/-- info: 'StatementCheck.distinct_order_count_upper_of_fixed_points_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.distinct_order_count_upper_of_fixed_points_at

/-- info: 'StatementCheck.distinct_order_count_upper_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.distinct_order_count_upper_proved

/-- info: 'StatementCheck.distinct_order_count_upper_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.distinct_order_count_upper_explicit

/-- info: 'StatementCheck.distinct_order_count_two_sided_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementCheck.distinct_order_count_two_sided_proved
