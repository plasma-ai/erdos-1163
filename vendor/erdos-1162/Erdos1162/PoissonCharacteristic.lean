module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Ring

/-!
# Characteristic function of the standardized Poisson difference

`standardizedPoissonDifference r` is the law of `(X - Y - r²/12)/(r/√6)` for independent Poisson
counts `X`, `Y` with rates `r²/8` and `r²/24`. `charFun_standardizedPoissonDifference` computes its
characteristic function at `t` as `exp((r²/8)(e^{iu} - 1 - iu) + (r²/24)(e^{-iu} - 1 + iu))` with
`u = t/(r/√6)`, a centered exponent with no linear term.
-/

@[expose] public section

open Complex MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

/-- The standardized difference of independent counts with rates `r²/8` and `r²/24`. -/
noncomputable def standardizedPoissonDifference (r : ℝ) : ProbabilityMeasure ℝ :=
  let b : ℝ≥0 := ⟨r ^ 2 / 8, by positivity⟩
  let v : ℝ≥0 := ⟨r ^ 2 / 24, by positivity⟩
  let μ := (poissonMeasure b).prod (poissonMeasure v)
  let f (p : ℕ × ℕ) : ℝ := (p.1 - (p.2 : ℝ) - r ^ 2 / 12) / (r / Real.sqrt 6)
  ⟨μ.map f, ⟨by
    rw [Measure.map_apply_of_aemeasurable (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

private theorem poisson_phase_integral (a : ℝ≥0) (u : ℝ) :
    ∫ k : ℕ, exp (I * (u : ℂ) * k) ∂poissonMeasure a =
      exp ((a : ℝ) * (exp (I * (u : ℂ)) - 1)) := by
  have h := charFun_map_cast_poissonMeasure a u
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- The centered characteristic exponent of the difference has no linear term. -/
theorem charFun_standardizedPoissonDifference (r t : ℝ) :
    let u : ℂ := ↑(t / (r / Real.sqrt 6))
    charFun (standardizedPoissonDifference r : Measure ℝ) t =
      exp (((r ^ 2 / 8 : ℝ) : ℂ) * (exp (I * u) - 1 - I * u) +
        ((r ^ 2 / 24 : ℝ) : ℂ) * (exp (-(I * u)) - 1 + I * u)) := by
  let b : ℝ≥0 := ⟨r ^ 2 / 8, by positivity⟩
  let v : ℝ≥0 := ⟨r ^ 2 / 24, by positivity⟩
  let u := t / (r / Real.sqrt 6)
  let w := I * (u : ℂ)
  let μ := (poissonMeasure b).prod (poissonMeasure v)
  let f (p : ℕ × ℕ) : ℝ := (p.1 - (p.2 : ℝ) - r ^ 2 / 12) / (r / Real.sqrt 6)
  change charFun (μ.map f) t =
    exp ((b : ℝ) * (exp w - 1 - w) + (v : ℝ) * (exp (-w) - 1 + w))
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  calc
    _ = ∫ p : ℕ × ℕ,
          (exp (w * p.1) * exp (-w * p.2)) * exp (-w * (r ^ 2 / 12 : ℝ)) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [← Complex.exp_add]
      congr 1
      dsimp [f, w, u]
      push_cast
      ring
    _ = ((∫ k : ℕ, exp (w * k) ∂poissonMeasure b) *
          (∫ k : ℕ, exp (-w * k) ∂poissonMeasure v)) *
          exp (-w * (r ^ 2 / 12 : ℝ)) := by
      rw [integral_mul_const]
      congr 1
      exact integral_prod_mul (fun k : ℕ => exp (w * k)) (fun k : ℕ => exp (-w * k))
    _ = _ := by
      have hb := poisson_phase_integral b u
      have hv := poisson_phase_integral v (-u)
      simp only [ofReal_neg, mul_neg] at hv
      rw [hb, hv, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      change ((r ^ 2 / 8 : ℝ) : ℂ) * (exp w - 1) +
          ((r ^ 2 / 24 : ℝ) : ℂ) * (exp (-w) - 1) + -w * (r ^ 2 / 12 : ℝ) =
          ((r ^ 2 / 8 : ℝ) : ℂ) * (exp w - 1 - w) +
            ((r ^ 2 / 24 : ℝ) : ℂ) * (exp (-w) - 1 + w)
      push_cast
      ring

end Erdos1162
