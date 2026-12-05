module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Poisson model for even orbit profiles

Defines the model laws on orbit counts: `pairMeasure r`, independent Poisson counts with means
`r²/8` (dihedral) and `r²/24` for the two degree-four orbit types; `lightMeasure r`, adding a
Poisson count of degree-two orbits with mean `r/2`; and `profileMeasure r`, adding a fourth Poisson
count with mean `r⁴/384`. Also defines `lightDegree`, the conditional probability `profileFraction`
at fixed rank `R` and odd marker `s`, and the standardized difference `pairFluctuation`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

/-- The two degree-four orbit counts, with the dihedral count first. -/
noncomputable def pairMeasure (r : ℝ≥0) : Measure (ℕ × ℕ) :=
  (poissonMeasure (r ^ 2 / 8)).prod
    (poissonMeasure (r ^ 2 / 24))

instance (r : ℝ≥0) : IsProbabilityMeasure (pairMeasure r) := by
  unfold pairMeasure
  infer_instance

/-- The light orbit counts with the degree-two count in the last coordinate. -/
noncomputable def lightMeasure (r : ℝ≥0) : Measure ((ℕ × ℕ) × ℕ) :=
  (pairMeasure r).prod (poissonMeasure (r / 2))

instance (r : ℝ≥0) : IsProbabilityMeasure (lightMeasure r) := by
  unfold lightMeasure
  infer_instance

/-- The binary rank contributed by the light orbits and a fixed odd marker. -/
def lightDegree (s : ℕ) (p : (ℕ × ℕ) × ℕ) : ℕ := p.2 + 2 * (p.1.1 + p.1.2) + s

/-- The joint counts of all four even orbit types before imposing their total rank. -/
noncomputable def profileMeasure (r : ℝ≥0) : Measure (((ℕ × ℕ) × ℕ) × ℕ) :=
  (lightMeasure r).prod (poissonMeasure (r ^ 4 / 384))

instance (r : ℝ≥0) : IsProbabilityMeasure (profileMeasure r) := by
  unfold profileMeasure
  infer_instance

/-- The conditional probability of a profile event at fixed rank and odd marker. -/
noncomputable def profileFraction (r : ℝ≥0) (R s : ℕ) (u : Set (((ℕ × ℕ) × ℕ) × ℕ)) : ℝ :=
  (profileMeasure r).real {p | p ∈ u ∧ lightDegree s p.1 + 4 * p.2 = R} /
    (profileMeasure r).real {p | lightDegree s p.1 + 4 * p.2 = R}

/-- The standardized difference of the two degree-four orbit counts. -/
noncomputable def pairFluctuation (r : ℝ≥0) (p : ℕ × ℕ) : ℝ :=
  ((p.1 : ℝ) - p.2 - (r : ℝ) ^ 2 / 12) / ((r : ℝ) / Real.sqrt 6)

end Erdos1162
