module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mean and variance of the Poisson distribution

For the Poisson distribution with rate `r`, the identity and the centered square are integrable,
with mean `r` (`poisson_integral_cast`) and variance `r` (`poisson_integral_centered_sq`), computed
from the first and second factorial moment sums.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

private noncomputable def mass (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-r) * (r : ℝ) ^ n / n.factorial

private lemma mass_succ_mul (r : ℝ≥0) (n : ℕ) :
    mass r (n + 1) * (n + 1 : ℕ) = r * mass r n := by
  simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private lemma poisson_first_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => mass r n * n) (r : ℝ) := by
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  have h' : HasSum (fun n : ℕ => mass r (n + 1) * (n + 1 : ℕ)) (r : ℝ) := by
    simp only [mul_one] at h
    exact h.congr_fun (fun n => mass_succ_mul r n)
  simpa using (hasSum_nat_add_iff (f := fun n : ℕ => mass r n * n) 1).mp h'

private lemma poisson_second_factorial_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => mass r n * n * ((n : ℝ) - 1)) ((r : ℝ) ^ 2) := by
  have h := (poisson_first_sum r).mul_left (r : ℝ)
  have h' : HasSum (fun n : ℕ => mass r (n + 1) * (n + 1 : ℕ) * (((n + 1 : ℕ) : ℝ) - 1))
      ((r : ℝ) ^ 2) := by
    rw [pow_two]
    apply h.congr_fun
    intro n
    rw [mass_succ_mul, Nat.cast_add_one, add_sub_cancel_right, mul_assoc]
  simpa using (hasSum_nat_add_iff (f := fun n : ℕ => mass r n * n * ((n : ℝ) - 1)) 1).mp h'

private lemma poisson_centered_second_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => mass r n * ((n : ℝ) - r) ^ 2) (r : ℝ) := by
  have h₀ : HasSum (mass r) 1 := hasSum_one_poissonMeasure r
  have h₁ := poisson_first_sum r
  have h := (((poisson_second_factorial_sum r).add h₁).sub (h₁.mul_left (2 * (r : ℝ)))).add
    (h₀.mul_left ((r : ℝ) ^ 2))
  have hh := h.congr_fun (g := fun n : ℕ => mass r n * ((n : ℝ) - r) ^ 2)
    (fun n => by ring)
  rwa [show (r : ℝ) ^ 2 + r - 2 * r * r + r ^ 2 * 1 = r by ring] at hh

theorem poisson_integrable_cast (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa [mass, Real.norm_eq_abs] using (poisson_first_sum r).summable

theorem poisson_integral_cast (r : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ∂poissonMeasure r = r := by
  simpa [integral_poissonMeasure, mass, smul_eq_mul] using (poisson_first_sum r).tsum_eq

theorem poisson_integrable_centered_sq (r : ℝ≥0) :
    Integrable (fun k : ℕ => ((k : ℝ) - r) ^ 2) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [mass, Real.norm_eq_abs, abs_pow, sq_abs] using
    (poisson_centered_second_sum r).summable

theorem poisson_integral_centered_sq (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) - r) ^ 2 ∂poissonMeasure r = r := by
  simpa [integral_poissonMeasure, mass, smul_eq_mul] using (poisson_centered_second_sum r).tsum_eq

end Erdos1162
