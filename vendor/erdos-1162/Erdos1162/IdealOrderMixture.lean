module

public import Erdos1162.IdealOrderLimit
public import Erdos1162.ProfileMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalProbability

/-!
# Ideal order model as a mixture over subspace ranks

At a fixed marker, `idealOrderMeasure_real_eq_profileDegreeMean` expresses the mass of a joint
profile and rank event as the degree-conditioned profile mean of its mass under the subspace rank
law. If `r → ∞` and eventually `⌊n/2⌋ = r/2 + r²/3 + r⁴/96`, `labelledProfile_order_cdf` shows that
the labelled profile model's `log₂` order, centered at `center n r` and scaled by `r/√24`, converges
in distribution to the standard normal for any sequence of Boolean parity parameters.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Erdos1162

/-- For a fixed marker, the probability of a joint profile and rank event is the
conditional mean of its probabilities under the independent subspace rank law. -/
theorem idealOrderMeasure_real_eq_profileDegreeMean (r : ℝ≥0) (R s : ℕ)
    (u : Set IdealSample) :
    (idealOrderMeasure r R s).real u = profileDegreeMean r R s
      (fun p => (subspaceRankLaw R).real (Prod.mk p ⁻¹' u)) := by
  have hu : MeasurableSet u := .of_discrete
  rw [idealOrderMeasure, measureReal_def, Measure.prod_apply hu,
    ← integral_toReal (measurable_measure_prodMk_left hu).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _),
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    profileDegreeMean, div_eq_inv_mul]
  rfl

/-- The order law of the labelled profile model has a standard Gaussian limit,
including when either odd marker can occur. -/
theorem labelledProfile_order_cdf {r : ℕ → ℝ≥0} (ε : ℕ → Bool)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hR : ∀ᶠ n in atTop, ((n / 2 : ℕ) : ℝ) =
      (r n : ℝ) / 2 + (r n : ℝ) ^ 2 / 3 + (r n : ℝ) ^ 4 / 96) (t : ℝ) :
    Tendsto (fun n => labelledProfileMean (n / 2) (ε n) (fun p =>
      (subspaceRankLaw (n / 2)).real {k |
        (Real.logb 2 (idealOrder p.2.toNat (p.1, k)) - center n (r n)) /
          ((r n : ℝ) / Real.sqrt 24) ≤ t}))
      atTop (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  apply labelledProfileMean_tendsto (r := r)
  · exact (hr.eventually_gt_atTop 0).mono fun _ h => h
  · intro s
    have hs : ∀ᶠ _ : ℕ in atTop, s.toNat ≤ 1 := .of_forall fun _ => by cases s <;> decide
    have h := idealOrder_cdf (s := fun _ => s.toNat) hr hs hR t
    simp only [idealOrderMeasure_real_eq_profileDegreeMean] at h
    exact h

end Erdos1162
