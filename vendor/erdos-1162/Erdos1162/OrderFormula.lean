module

public import Erdos1162.Statement
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# Standardized order as a Poisson fluctuation

For natural numbers `n,a,v,b,e,s,k` and real `r`, put `R = ⌊n/2⌋`. Under the rank constraint
`a+2v+2b+4e+s = R`, `standardized_order_eq_fluctuation` expresses
`(log₂(2^(k+b+e)·3^s) - center n r)/(r/√24)` as the Poisson fluctuation `(b-v-r²/12)/(r/√6)` plus
the correction `(k-R/2-(a-r/2)/4+s·(log₂ 3-1/4))/(r/√24)`, with real arithmetic after taking the
floor.
-/

public section

namespace Erdos1162

/-- Under the rank constraint the normalized logarithm splits into the
Poisson difference and the corrections from the subspace, degree-two orbits and marker. -/
theorem standardized_order_eq_fluctuation {n a v b e s k : ℕ} (r : ℝ)
    (hrank : a + 2 * v + 2 * b + 4 * e + s = n / 2) :
    (Real.logb 2 (↑(2 ^ (k + b + e) * 3 ^ s : ℕ) : ℝ) - center n r) /
        (r / Real.sqrt 24) =
      ((b : ℝ) - v - r ^ 2 / 12) / (r / Real.sqrt 6) +
      ((k : ℝ) - ((n / 2 : ℕ) : ℝ) / 2 - ((a : ℝ) - r / 2) / 4 +
        (s : ℝ) * (Real.logb 2 3 - 1 / 4)) / (r / Real.sqrt 24) := by
  have h : (a : ℝ) + 2 * v + 2 * b + 4 * e + s = (↑(n / 2) : ℝ) := by
    exact_mod_cast hrank
  have hs : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 4 * 6 by norm_num, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    norm_num
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), center, hs, ← h]
  simp only [div_div_eq_mul_div]
  push_cast
  ring

end Erdos1162
