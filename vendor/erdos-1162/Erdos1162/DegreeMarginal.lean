module

public import Erdos1162.PoissonConditioning
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Degree marginal of a heavy Poisson count

Let `K` be a Poisson count of mean `r > 0` independent of the light data, including a count `L`.
Dividing the joint mass of a light event and `L + 4K = R` by the Poisson modal mass gives a weighted
integral, and conditioning on the degree gives a ratio of weighted integrals. For square-integrable
`L`, the scaled joint mass differs from the probability of the light event intersected with
`L ≡ R mod 4` by at most `(E[(L - (R - 4r))²]/8 + 2)/r`, uniformly over measurable light events
(`degree_marginal_bound`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

/-- Dividing by the modal heavy mass makes the exact degree event an integral
of the relative Poisson weight over the possible light configurations. -/
theorem degree_joint_eq_weight_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : ℝ≥0) (R : ℕ)
    {L : Ω → ℕ} (hL : Measurable L) {U : Set Ω} (hU : MeasurableSet U) :
    (μ.prod (poissonMeasure r)).real {p : Ω × ℕ | p.1 ∈ U ∧ L p.1 + 4 * p.2 = R} /
      (poissonMeasure r).real {⌊(r : ℝ)⌋₊} =
        ∫ x in U, poissonDegreeWeight r R (L x) ∂μ := by
  classical
  let J := {p : Ω × ℕ | p.1 ∈ U ∧ L p.1 + 4 * p.2 = R}
  have hJ : MeasurableSet J := by
    apply (hU.preimage measurable_fst).inter
    exact measurableSet_eq_fun ((hL.comp measurable_fst).add (measurable_const.mul measurable_snd))
      measurable_const
  change (μ.prod _).real J / _ = _
  rw [← integral_indicator_one hJ]
  erw [integral_prod _ ((integrable_const (1 : ℝ)).indicator hJ)]
  rw [← integral_div, ← integral_indicator hU]
  congr with x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, poissonDegreeWeight]
    have he : (∫ k, J.indicator (fun _ => (1 : ℝ)) (x, k) ∂poissonMeasure r) =
        (poissonMeasure r).real {k | L x + 4 * k = R} := by
      rw [← integral_indicator_one (μ := poissonMeasure r) (s := {k | L x + 4 * k = R}) .of_discrete]
      congr with k
      simp [J, Set.indicator_apply, hx]
    rw [he]
    split_ifs with h
    · congr 2
      ext k
      change (L x + 4 * k = R) ↔ _
      simp only [Set.mem_singleton_iff]
      omega
    · have hempty : {k : ℕ | L x + 4 * k = R} = ∅ := by
        ext k
        change (L x + 4 * k = R) ↔ False
        rw [iff_false]
        intro hk
        exact h ⟨by omega, by omega⟩
      simp [hempty]
  · simp [J, hx]

/-- The conditional probability of a light event given the degree constraint is
the ratio of its weighted mass to the total weighted mass. -/
theorem degree_conditional_eq_weight_ratio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {r : ℝ≥0} (hr : 0 < r) (R : ℕ)
    {L : Ω → ℕ} (hL : Measurable L) {U : Set Ω} (hU : MeasurableSet U) :
    (μ.prod (poissonMeasure r)).real {p : Ω × ℕ | p.1 ∈ U ∧ L p.1 + 4 * p.2 = R} /
      (μ.prod (poissonMeasure r)).real {p : Ω × ℕ | L p.1 + 4 * p.2 = R} =
        (∫ x in U, poissonDegreeWeight r R (L x) ∂μ) /
          ∫ x, poissonDegreeWeight r R (L x) ∂μ := by
  have hall := degree_joint_eq_weight_integral μ r R hL MeasurableSet.univ
  simp only [Set.mem_univ, true_and, Measure.restrict_univ] at hall
  rw [← degree_joint_eq_weight_integral μ r R hL hU, ← hall, div_div_div_cancel_right₀]
  exact (poissonMeasure_real_singleton_pos _ hr).ne'

/-- Uniformly over events, replacing the exact degree by its residue costs at
most a second-moment error after division by the heavy Poisson modal mass. -/
theorem degree_marginal_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → ℕ) (U : Set Ω) (R : ℕ)
    {r : ℝ≥0} (hr : 0 < r) (hL : Measurable L) (hU : MeasurableSet U)
    (h₂ : Integrable (fun x => ((L x : ℝ) - ((R : ℝ) - 4 * r)) ^ 2) μ) :
    |(μ.prod (poissonMeasure r)).real {p : Ω × ℕ | p.1 ∈ U ∧ L p.1 + 4 * p.2 = R} /
      (poissonMeasure r).real {⌊(r : ℝ)⌋₊} - μ.real {x | x ∈ U ∧ L x % 4 = R % 4}| ≤
        ((∫ x, ((L x : ℝ) - ((R : ℝ) - 4 * r)) ^ 2 ∂μ) / 8 + 2) / r := by
  rw [degree_joint_eq_weight_integral μ r R hL hU]
  exact poissonDegreeWeight_integral_gap hr R hL U h₂

end Erdos1162
