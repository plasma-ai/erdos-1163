module

public import Erdos1163.OrderDecompositionArithmetic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree budgets for direct powers of simple groups

If `r ≥ 2`, `m ≥ 2` and `m ^ r ≤ d ^ 2`, then `r m ≤ 3 d`
(`simpleProduct_mul_index_le_three_mul_degree`). The prime weight of `r!` is at most `r ^ 2`
(`primeWeight_factorial_le_sq`), and at most `6 d` when `2 ^ r ≤ d ^ 2`
(`primeWeight_factorial_le_six_mul_degree`), bounding the contribution of the coordinate permutation
group.
-/

@[expose] public section

namespace Erdos1163

private theorem sq_le_eight_mul_two_pow_sub (r : ℕ) (hr : 2 ≤ r) :
    r ^ 2 ≤ 8 * 2 ^ (r - 2) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr₃ : 3 ≤ r
    · calc
        (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith [Nat.mul_le_mul_right r hr₃]
        _ ≤ 2 * (8 * 2 ^ (r - 2)) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = 8 * 2 ^ (r + 1 - 2) := by
          rw [show r + 1 - 2 = (r - 2) + 1 by omega, pow_succ]
          ring
    · interval_cases r <;> decide

/-- The sum of the factor indices fits a linear degree budget whenever
their product is bounded by the square of the degree. -/
theorem simpleProduct_mul_index_le_three_mul_degree {r m d : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m)
    (hdegree : m ^ r ≤ d ^ 2) : r * m ≤ 3 * d := by
  have hsquare : (r * m) ^ 2 ≤ (3 * d) ^ 2 := by
    calc
      _ = r ^ 2 * m ^ 2 := mul_pow _ _ _
      _ ≤ (8 * 2 ^ (r - 2)) * m ^ 2 := Nat.mul_le_mul_right _ (sq_le_eight_mul_two_pow_sub r hr)
      _ ≤ (8 * m ^ (r - 2)) * m ^ 2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
      _ = 8 * m ^ r := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
      _ ≤ 8 * d ^ 2 := Nat.mul_le_mul_left _ hdegree
      _ ≤ 9 * d ^ 2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  by_contra! hlt
  exact (not_lt_of_ge hsquare) (Nat.pow_lt_pow_left hlt (by decide))

private theorem fourth_pow_le_thirty_six_mul_two_pow (r : ℕ) : r ^ 4 ≤ 36 * 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases hr : 6 ≤ r
    · have hstep : (r + 1) ^ 4 ≤ 2 * r ^ 4 := by
        have h := Nat.pow_le_pow_left (show 6 * (r + 1) ≤ 7 * r by omega) 4
        simp only [mul_pow] at h
        change 1296 * (r + 1) ^ 4 ≤ 2401 * r ^ 4 at h
        omega
      calc
        (r + 1) ^ 4 ≤ 2 * r ^ 4 := hstep
        _ ≤ 2 * (36 * 2 ^ r) := Nat.mul_le_mul_left _ ih
        _ = 36 * 2 ^ (r + 1) := by rw [pow_succ]; ring
    · interval_cases r <;> decide

/-- A factorial's prime weight is bounded by the square of its degree. -/
theorem primeWeight_factorial_le_sq (r : ℕ) : primeWeight r.factorial ≤ r ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, primeWeight_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    have h := primeWeight_le_sub_one (r + 1)
    rw [Nat.add_sub_cancel] at h
    nlinarith

/-- The coordinate permutation group contributes at most six times the
degree to the prime weight when the degree squared bounds `2 ^ r`. -/
theorem primeWeight_factorial_le_six_mul_degree {r d : ℕ} (hdegree : 2 ^ r ≤ d ^ 2) :
    primeWeight r.factorial ≤ 6 * d := by
  have hpow : (r ^ 2) ^ 2 ≤ (6 * d) ^ 2 := by
    calc
      _ = r ^ 4 := by ring
      _ ≤ 36 * 2 ^ r := fourth_pow_le_thirty_six_mul_two_pow r
      _ ≤ 36 * d ^ 2 := Nat.mul_le_mul_left _ hdegree
      _ = _ := by ring
  refine (primeWeight_factorial_le_sq r).trans ?_
  by_contra! hlt
  exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_left hlt (by decide))

end Erdos1163
