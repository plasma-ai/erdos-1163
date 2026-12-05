module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Statement of Erdős Problem 1163: the law of uniform subgroup orders

The definitions here repeat those of `Challenge.lean` for the proof
development. Comparator requires them to agree exactly.
-/

@[expose] public section

namespace Erdos1163

/-- The proportion of actual subgroups of `S_n` satisfying `P`, each subgroup counted once. -/
noncomputable def fraction (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) : ℝ :=
  (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // P H} : ℝ) /
    Nat.card (Subgroup (Equiv.Perm (Fin n)))

/-- The order is a power of two in even degree and three times a power of two in odd degree. -/
def goodOrder (n order : ℕ) : Prop :=
  ∃ k : ℕ, order = (if n % 2 = 0 then 1 else 3) * 2 ^ k

/-- The center of the exponent of two, with `r` the positive saddle parameter. -/
noncomputable def exponentCenter (n : ℕ) (r : ℝ) : ℝ :=
  3 * ((n / 2 : ℕ) : ℝ) / 4 + r ^ 2 / 24 - r / 8

/-- The set of group orders attained by actual subgroups of the symmetric group. -/
def attainableOrders (n : ℕ) : Set ℕ :=
  Set.range fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H

/-- The natural logarithm of the number of distinct subgroup orders of `S_n`. -/
noncomputable def logCount (n : ℕ) : ℝ := Real.log (attainableOrders n).ncard

/-- Each occurrence of a prime factor `p` contributes `p - 1` to the weight. -/
def primeWeight (R : ℕ) : ℕ :=
  ∑ p ∈ R.primeFactors, (p - 1) * R.factorization p

/-- The order `m` is a product of factors `d! / 2` and a positive remainder.
The sum of the factorial degrees and the prime weight of the remainder
are each at most `B`. -/
def OrderDecomposition (B m : ℕ) : Prop :=
  ∃ k R : ℕ, ∃ d : Fin k → ℕ, (∀ j, 2 ≤ d j) ∧ 0 < R ∧
    m = R * ∏ j, ((d j).factorial / 2) ∧ (∑ j, d j) ≤ B ∧ primeWeight R ≤ B

end Erdos1163
