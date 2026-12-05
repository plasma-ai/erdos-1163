module

public import Erdos1162.PoissonCharacteristic
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gaussian limit of the standardized Poisson difference

As `r → ∞`, `standardizedPoissonDifference r` converges weakly to the standard normal distribution
(`standardizedPoissonDifference_tendsto`), by convergence of the characteristic functions, and its
distribution function converges to the standard normal one at every real threshold
(`standardizedPoissonDifference_cdf`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Erdos1162

private theorem tendsto_scaled_exp_remainder (c : ℂ) :
    Tendsto (fun r : ℝ => (r : ℂ) ^ 2 *
      (Complex.exp (c / r) - 1 - c / r)) atTop (𝓝 (c ^ 2 / 2)) := by
  by_cases hc : c = 0
  · simp [hc]
  have hz : Tendsto (fun r : ℝ => c / (r : ℂ)) atTop (𝓝 0) := by
    have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using hi.const_mul c
  have hdiv := ((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero).comp hz
  have h : Tendsto (fun r : ℝ =>
      (Complex.exp (c / r) - (1 + c / r + (c / r)^2 / 2)) /
        (c / r)^2) atTop (𝓝 0) := by
    simpa [Function.comp_def, Finset.sum_range_succ, Nat.factorial, add_assoc] using hdiv
  have hlim := (h.add_const (1 / 2 : ℂ)).const_mul (c ^ 2)
  simp only [zero_add, mul_one_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hr', hc]
  ring

private theorem tendsto_poisson_difference_exponent (t : ℝ) :
    Tendsto (fun r : ℝ =>
      ((r : ℂ) ^ 2 / 8) * (Complex.exp (Complex.I * (t / (r / Real.sqrt 6) : ℝ)) -
        1 - Complex.I * (t / (r / Real.sqrt 6) : ℝ)) +
      ((r : ℂ) ^ 2 / 24) * (Complex.exp (-Complex.I * (t / (r / Real.sqrt 6) : ℝ)) -
        1 + Complex.I * (t / (r / Real.sqrt 6) : ℝ))) atTop
      (𝓝 (-(t : ℂ)^2 / 2)) := by
  let c : ℂ := Complex.I * t * (Real.sqrt 6 : ℝ)
  have hs : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (6 : ℝ) by norm_num)
  have h := ((tendsto_scaled_exp_remainder c).div_const 8).add
    ((tendsto_scaled_exp_remainder (-c)).div_const 24)
  have hc : c ^ 2 / 2 / 8 + (-c) ^ 2 / 2 / 24 = -(t : ℂ) ^ 2 / 2 := by
    simp only [c, neg_sq, mul_pow, hs, Complex.I_sq]
    ring
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards with r
  have ht : Complex.I * ((t / (r / Real.sqrt 6) : ℝ) : ℂ) = c / r := by
    simp only [c, Complex.ofReal_div, div_div_eq_mul_div, Complex.ofReal_mul]
    ring
  simp only [ht, neg_mul, ← neg_div, ← sub_neg_eq_add]
  ring

/-- As the saddle parameter grows, the standardized Poisson difference converges
weakly to the standard normal distribution. -/
theorem standardizedPoissonDifference_tendsto (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => standardizedPoissonDifference (r n)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto (fun n => charFun (standardizedPoissonDifference (r n) : Measure ℝ) t)
    atTop (𝓝 (charFun (gaussianReal 0 1) t))
  simp only [charFun_standardizedPoissonDifference, charFun_gaussianReal, NNReal.coe_one,
    Complex.ofReal_zero, mul_zero, zero_mul, Complex.ofReal_one, one_mul, zero_sub,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  simpa [Function.comp_def, neg_mul, Complex.ofReal_div, neg_div] using
    (Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_poisson_difference_exponent t).comp hr))

/-- The unconditioned fluctuation has a standard normal limit at every real threshold. -/
theorem standardizedPoissonDifference_cdf (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (t : ℝ) :
    Tendsto (fun n => ((standardizedPoissonDifference (r n) : Measure ℝ) (Set.Iic t)).toReal)
      atTop (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  have hbdry : gaussianReal 0 1 (frontier (Set.Iic t)) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    simp
  have hIic := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (standardizedPoissonDifference_tendsto r hr) hbdry
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hIic

end Erdos1162
