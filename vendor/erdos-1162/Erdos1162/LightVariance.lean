module

public import Erdos1162.PoissonMoments
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic.Linarith

/-!
# Second moment of the light degree without independence

For random variables `A`, `V`, `B` with Poisson laws of means `a`, `v`, `b`, not assumed
independent, the squared deviation of `A + 2V + 2B + s` from `a + 2v + 2b` is integrable and has
integral at most `4(a + 4v + 4b + s²)` (`light_degree_second_moment`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

private theorem weighted_square_bound (a v b s : ℝ) :
    (a + 2 * v + 2 * b + s) ^ 2 ≤ 4 * (a ^ 2 + 4 * v ^ 2 + 4 * b ^ 2 + s ^ 2) := by
  nlinarith [sq_nonneg (a - 2 * v), sq_nonneg (a - 2 * b), sq_nonneg (a - s),
    sq_nonneg (2 * v - 2 * b), sq_nonneg (2 * v - s), sq_nonneg (2 * b - s)]

/-- The light degree has a quadratic moment bound even without independence of its coordinates. -/
theorem light_degree_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A V B : Ω → ℕ} {a v b : ℝ≥0} (s : ℝ)
    (hA : HasLaw A (poissonMeasure a) P) (hV : HasLaw V (poissonMeasure v) P)
    (hB : HasLaw B (poissonMeasure b) P) :
    let L := fun ω => ((A ω : ℝ) + 2 * V ω + 2 * B ω + s) - (a + 2 * (v : ℝ) + 2 * b)
    Integrable (fun ω => L ω ^ 2) P ∧
      (∫ ω, L ω ^ 2 ∂P) ≤ 4 * ((a : ℝ) + 4 * v + 4 * b + s ^ 2) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  let Y (c : ℝ≥0) (X : Ω → ℕ) (ω : Ω) : ℝ := ((X ω : ℝ) - c) ^ 2
  have hmoment (c : ℝ≥0) (X : Ω → ℕ) (hX : HasLaw X (poissonMeasure c) P) :
      Integrable (Y c X) P ∧ (∫ ω, Y c X ω ∂P) = c := by
    have h := poisson_integrable_centered_sq c
    rw [← hX.map_eq] at h
    exact ⟨h.comp_aemeasurable hX.aemeasurable,
      (hX.integral_comp (f := fun k : ℕ => ((k : ℝ) - c) ^ 2) (by fun_prop)).trans (poisson_integral_centered_sq c)⟩
  obtain ⟨hAi, hAe⟩ := hmoment a A hA
  obtain ⟨hVi, hVe⟩ := hmoment v V hV
  obtain ⟨hBi, hBe⟩ := hmoment b B hB
  let U (ω : Ω) := 4 * (Y a A ω + 4 * Y v V ω + 4 * Y b B ω + s ^ 2)
  have hU : Integrable U P :=
    (((hAi.add (hVi.const_mul 4)).add (hBi.const_mul 4)).add (integrable_const (s^2))).const_mul 4
  intro L
  have hle (ω : Ω) : L ω ^ 2 ≤ U ω := by
    dsimp [L, U, Y]
    calc _ = (((A ω : ℝ) - a) + 2 * ((V ω : ℝ) - v) + 2 * ((B ω : ℝ) - b) + s) ^ 2 := by ring
         _ ≤ _ := weighted_square_bound _ _ _ _
  have hLi : Integrable (fun ω => L ω ^ 2) P := by
    apply hU.mono'
    · dsimp [L]
      have hcast (X : Ω → ℕ) (h : AEMeasurable X P) :
          AEStronglyMeasurable (fun ω => (X ω : ℝ)) P :=
        ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable h).aestronglyMeasurable
      have hmA := hcast A hA.aemeasurable
      have hmV := hcast V hV.aemeasurable
      have hmB := hcast B hB.aemeasurable
      fun_prop
    · exact ae_of_all _ fun ω => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (L ω))] using hle ω
  refine ⟨hLi, (integral_mono hLi hU hle).trans_eq ?_⟩
  dsimp only [U]
  have hAV : Integrable (fun ω => Y a A ω + 4 * Y v V ω) P := hAi.add (hVi.const_mul 4)
  have hAVB : Integrable (fun ω => Y a A ω + 4 * Y v V ω + 4 * Y b B ω) P :=
    hAV.add (hBi.const_mul 4)
  rw [integral_const_mul, integral_add hAVB (integrable_const _), integral_add hAV (hBi.const_mul 4),
      integral_add hAi (hVi.const_mul 4), integral_const_mul, integral_const_mul]
  simp [hAe, hVe, hBe]

end Erdos1162
