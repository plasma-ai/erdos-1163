module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.IsBounded

/-!
# Counts with subquadratic exponent

A function `c : ℕ → ℕ` has subquadratic exponent when `c n ≤ B * 2 ^ (ε * n ^ 2)` for every
`n`, for each `ε > 0` and some constant `B ≥ 0`. Eventual bounds `c n ≤ 2 ^ (ε * n ^ 2)` for
every `ε > 0` already give this, because only finitely many terms precede the bound.
-/

@[expose] public section

open Filter

namespace Erdos1162

/-- A function `c : ℕ → ℕ` has subquadratic exponent if for every real `ε > 0` there is a real
`B ≥ 0` with `c n ≤ B * 2 ^ (ε * n ^ 2)` for every `n`, that is `c n ≪_ε 2 ^ (ε * n ^ 2)`. -/
def HasSubquadraticExponent (c : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (c n : ℝ) ≤ B * (2 : ℝ) ^ (ε * (n : ℝ) ^ 2)

/-- If for every `ε > 0` one has `c n ≤ 2 ^ (ε * n ^ 2)` for all sufficiently large `n`, then `c`
has subquadratic exponent. -/
theorem hasSubquadraticExponent_of_eventually_le {c : ℕ → ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c n : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ 2)) :
    HasSubquadraticExponent c := by
  intro ε hε
  let ratio (n : ℕ) : ℝ := (c n : ℝ) / (2 : ℝ) ^ (ε * (n : ℝ) ^ 2)
  have hbounded : IsBoundedUnder (· ≤ ·) atTop ratio :=
    isBoundedUnder_of_eventually_le ((h ε hε).mono fun n hn => (div_le_one (by positivity)).mpr hn)
  obtain ⟨B, hB⟩ := hbounded.bddAbove_range
  refine ⟨max B 0, le_max_right B 0, fun n => ?_⟩
  have hpos : 0 < (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := by positivity
  calc
    (c n : ℝ) = ratio n * (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := (div_mul_cancel₀ _ hpos.ne').symm
    _ ≤ max B 0 * (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right ((hB ⟨n, rfl⟩).trans (le_max_left B 0)) hpos.le

end Erdos1162
