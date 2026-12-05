module

public import Erdos1162.Model
public import Erdos1162.LightVariance
import Mathlib.Tactic.Linarith

/-!
# Second moment of the light degree

Under `lightMeasure r`, the squared deviation of `lightDegree s` from its unmarked mean `r/2 + r²/3`
is integrable (`lightDegree_sq_integrable`), and for either allowed marker `s ≤ 1` its integral is
at most `8(1 + r²)` (`lightDegree_second_moment_bound`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

private lemma lightDegree_moment (r : ℝ≥0) (s : ℕ) :
    let f := fun p => ((lightDegree s p : ℝ) - ((r : ℝ) / 2 + (r : ℝ) ^ 2 / 3)) ^ 2
    Integrable f (lightMeasure r) ∧
      ∫ p, f p ∂lightMeasure r ≤ 4 * ((r : ℝ) / 2 + 2 * (r : ℝ) ^ 2 / 3 + (s : ℝ) ^ 2) := by
  let a := r / 2
  let b : ℝ≥0 := r ^ 2 / 8
  let v : ℝ≥0 := r ^ 2 / 24
  have hpair : MeasurePreserving Prod.fst (lightMeasure r) (pairMeasure r) :=
    measurePreserving_fst (μ := pairMeasure r) (ν := poissonMeasure a)
  have ha : HasLaw Prod.snd (poissonMeasure a) (lightMeasure r) :=
    (measurePreserving_snd (μ := pairMeasure r) (ν := poissonMeasure a)).hasLaw
  have hb := ((measurePreserving_fst (μ := poissonMeasure b) (ν := poissonMeasure v)).comp hpair).hasLaw
  have hv := ((measurePreserving_snd (μ := poissonMeasure b) (ν := poissonMeasure v)).comp hpair).hasLaw
  have h := light_degree_second_moment (s : ℝ) ha hb hv
  have heq (p : (ℕ × ℕ) × ℕ) : (lightDegree s p : ℝ) - ((r : ℝ) / 2 + (r : ℝ) ^ 2 / 3) =
      ((p.2 : ℝ) + 2 * p.1.1 + 2 * p.1.2 + s) - (a + 2 * (b : ℝ) + 2 * v) := by
    dsimp [lightDegree, a, b, v]
    push_cast
    ring
  simp_rw [heq]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  dsimp [a, b, v]
  ring

/-- The square of the light degree's deviation from its unmarked mean is integrable. -/
theorem lightDegree_sq_integrable (r : ℝ≥0) (s : ℕ) :
    Integrable (fun p => ((lightDegree s p : ℝ) - ((r : ℝ) / 2 + (r : ℝ) ^ 2 / 3)) ^ 2)
      (lightMeasure r) := (lightDegree_moment r s).1

/-- Adding either allowed marker preserves a quadratic bound in the saddle parameter. -/
theorem lightDegree_second_moment_bound (r : ℝ≥0) (s : ℕ) (hs : s ≤ 1) :
    ∫ p, ((lightDegree s p : ℝ) - ((r : ℝ) / 2 + (r : ℝ) ^ 2 / 3)) ^ 2 ∂lightMeasure r ≤
      8 * (1 + (r : ℝ) ^ 2) := by
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hs'' := mul_le_mul hs' hs' (Nat.cast_nonneg s (α := ℝ)) zero_le_one
  nlinarith [(lightDegree_moment r s).2, sq_nonneg ((r : ℝ) - 1)]

end Erdos1162
