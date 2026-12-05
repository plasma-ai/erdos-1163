module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Statement of Erdős Problem 1162: counts and orders of subgroups of the symmetric group

The definitions here repeat those of `Challenge.lean` for the proof
development; Comparator requires them to agree exactly.
-/

@[expose] public section

open Filter

open PowerSeries

namespace Erdos1162

/-- The proportion of subgroups of `Equiv.Perm (Fin n)` that satisfy `P`, each subgroup
counted once. -/
noncomputable def fraction (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) : ℝ :=
  (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // P H} : ℝ) /
    Nat.card (Subgroup (Equiv.Perm (Fin n)))

/-- The center `3 ⌊n/2⌋ / 4 + r² / 24 - r / 8` of the base-two logarithm of the
subgroup order. -/
noncomputable def center (n : ℕ) (r : ℝ) : ℝ :=
  3 * ((n / 2 : ℕ) : ℝ) / 4 + r ^ 2 / 24 - r / 8

/-- Sarid's explicit leading term `n! G_R [y^R] (1 + y/6)^ε exp(y/2 + y²/6 + y⁴/384)` for
the number of subgroups of the symmetric group, where `R = ⌊n/2⌋`, `ε = n mod 2` and `G_R`
is the number of subspaces of `(ZMod 2)^R`. -/
noncomputable def subgroupCountBenchmark (n : ℕ) : ℝ :=
  let R := n / 2
  let ε := n % 2
  n.factorial * (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) *
    coeff R ((1 + C (1 / 6 : ℝ) * X) ^ ε *
      (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X ^ 2 + C (1 / 384 : ℝ) * X ^ 4))

/-- The number of subgroups of `Equiv.Perm (Fin n)` divided by the leading term tends
to one. -/
def SubgroupCountingAsymptotic : Prop :=
  Tendsto (fun n => (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) / subgroupCountBenchmark n)
    atTop (nhds 1)

end Erdos1162
