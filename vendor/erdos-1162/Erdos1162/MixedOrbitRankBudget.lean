module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

/-!
# Arithmetic budget for mixed orbit ranks

Proves the natural-number inequality `mixedOrbitRank_budget`: if `16a + B ≤ 8n` then
`1152((a+1)²/4 + 2(((n-2a)/3+2)²/4)) + nB ≤ 72n² + 768n + 2592`. The deficit from the pair and
quartet fibers thus pays a cost linear in the degree per remaining point in the subgroup-count
exponent.
-/

public section

namespace Erdos1162

/-- The deficit from the pair and quartet fibers pays a linear-in-degree
cost per remaining point in the subgroup-count exponent. -/
theorem mixedOrbitRank_budget {n a B : ℕ} (h : 16*a + B ≤ 8*n) :
    1152 * ((a+1)^2/4 + 2*((((n-2*a)/3+2)^2)/4)) + n*B ≤ 72*n^2 + 768*n + 2592 := by
  let d := n - 2*a
  let b := d/3 + 1
  let e := (a + 1)^2/4 + 2 * ((b + 1)^2/4)
  change 1152*e + n*B ≤ _
  have hn : n = 2*a + d := by dsimp [d]; omega
  have hB : B ≤ 8*d := by omega
  have hb : 3*(b+1) ≤ d+6 := by dsimp [b]; omega
  have h₁ := Nat.mul_div_le ((a+1)^2) 4
  have h₂ := Nat.mul_div_le ((b+1)^2) 4
  have hbudget : 144*e + n*d ≤ 9*n^2 + 96*n + 324 := by
    dsimp only [e]
    rw [hn]
    nlinarith only [h₁, h₂, Nat.pow_le_pow_left hb 2, Nat.zero_le (a*d), Nat.zero_le a]
  nlinarith only [hbudget, Nat.mul_le_mul_left n hB]

end Erdos1162
