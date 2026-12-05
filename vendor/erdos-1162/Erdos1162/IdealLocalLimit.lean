module

public import Erdos1162.LocalOrderSmoothing
import Erdos1162.ConditionedLimit
import Erdos1162.ProfileMeasure
import Mathlib.Probability.ConditionalProbability

/-!
# Local limit for the ideal order exponent

Under the degree constraint `⌊n/2⌋ = r/2 + r²/3 + r⁴/96` with `r → ∞` and an odd marker `s ≤ 1`,
`idealOrder_exponent_local_limit` gives a Gaussian local limit for the binary order exponent under
`idealOrderMeasure`: its point probabilities, scaled by `r/√24`, are eventually uniformly close at
every integer `h` to the standard normal density at `(h - center n r)/(r/√24)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Erdos1162

private theorem idealOrder_mass_error {r : ℝ≥0} (hr : 0 < r) (R s : ℕ) (hs : s ≤ 1) (h : ℤ)
    (hR : (R : ℝ) = (r : ℝ)/2 + (r : ℝ)^2/3 + (r : ℝ)^4/96) (hfit : s ≤ R) :
    |(profileDegreeMass r R s / (poissonMeasure (r^4/384)).real {⌊(r : ℝ)^4/384⌋₊}) *
      (idealOrderMeasure r R s).real {x | (x.2 + x.1.1.1.1 + x.1.2 : ℤ) = h} -
      ∫ k, orderResidueMass r R s k h ∂subspaceRankLaw R| ≤
        ((8*(1+(r:ℝ)^2))/8+2) / ((r:ℝ)^4/384) := by
  let V := {p : EvenProfile | lightDegree s p.1 + 4*p.2 = R}
  let U (k : ℕ) := {p : EvenProfile | (k + p.1.1.1 + p.2 : ℤ) = h}
  let D := profileDegreeMass r R s
  let M := (poissonMeasure (r^4/384)).real {⌊(r : ℝ)^4/384⌋₊}
  let f (k : ℕ) := (cond (profileMeasure r) V).real (U k)
  let g (k : ℕ) := orderResidueMass r R s k h
  have hD : 0 < D := (profile_degree_mass_pos_iff hr _ _).2 hfit
  have hf (k : ℕ) : D / M * f k = (profileMeasure r).real {p | p ∈ U k ∧ p ∈ V} / M := by
    have he : V ∩ U k = {p | p ∈ U k ∧ p ∈ V} := Set.ext fun _ => and_comm
    dsimp only [f]
    rw [measureReal_def, cond_apply .of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv, he]
    change D / M * (D⁻¹ * _) = _
    field_simp [hD.ne']
    rfl
  have hF : Integrable f (subspaceRankLaw R) :=
    (integrable_const (1:ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun k => (abs_of_nonneg (measureReal_nonneg (μ := cond (profileMeasure r) V))).trans_le measureReal_le_one)
  have hG : Integrable g (subspaceRankLaw R) := by
    apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro k
    change ‖∫ a : ℕ, (if (a+s)%2 = R%2 then _ else 0) ∂poissonMeasure (r/2)‖ ≤ 1
    apply (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
    apply ae_of_all
    intro a
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, measureReal_le_one]
  have hbound := norm_integral_le_of_norm_le_const (μ := subspaceRankLaw R)
    (f := fun k => D / M * f k - g k)
    (ae_of_all _ fun k => by
      change |D / M * f k - g k| ≤ _
      rw [hf]
      exact orderExponent_joint_error hr R s k h hs hR)
  rw [integral_sub (hF.const_mul _) hG, integral_const_mul, Real.norm_eq_abs, probReal_univ, mul_one] at hbound
  rw [idealOrderMeasure, prod_event_real_right _ _ _ .of_discrete]
  exact hbound

private theorem scaled_degree_error_tendsto {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) :
    Tendsto (fun n => ((r n : ℝ)/Real.sqrt 6) * (((8*(1+(r n : ℝ)^2))/8+2) / ((r n : ℝ)^4/384)))
      atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp hr
  have ht := (hi.const_mul (384/Real.sqrt 6)).add ((hi.pow 3).const_mul (1152/Real.sqrt 6))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  change _ * ((r n : ℝ))⁻¹ + _ * ((r n : ℝ))⁻¹ ^ 3 = _
  field_simp [hn.ne']
  ring

/-- Under the exact degree constraint and either admissible odd marker, the
binary order exponent has the Gaussian local limit uniformly at every integer. -/
theorem idealOrder_exponent_local_limit {r : ℕ → ℝ≥0} (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (s : ℕ → ℕ) (hs : ∀ᶠ n in atTop, s n ≤ 1)
    (hR : ∀ᶠ n in atTop, ((n/2 : ℕ) : ℝ) = (r n : ℝ)/2 + (r n : ℝ)^2/3 + (r n : ℝ)^4/96) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h : ℤ,
      |((r n : ℝ)/Real.sqrt 24) * (idealOrderMeasure (r n) (n/2) (s n)).real
          {x | (x.2 + x.1.1.1.1 + x.1.2 : ℤ) = h} -
        gaussianPDFReal 0 1 (((h : ℝ)-center n (r n))/((r n : ℝ)/Real.sqrt 24))| < ε := by
  intro ε hε
  let c := min (ε/32) (1/16)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcε : 32*c ≤ ε := by linarith [min_le_left (ε/32) (1/16:ℝ)]
  have hc1 : c ≤ 1/16 := min_le_right ..
  have hmass := degree_mass_tendsto hr hs hR
  filter_upwards [hs, hR, eventually_ge_atTop 2, hr.eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp hmass c hc, (scaled_degree_error_tendsto hr).eventually_lt_const hc,
    orderResidueMass_local_limit hr s hs c hc] with n hsn hRn hn hrn hden hscaled hloc
  intro h
  let d := (r n : ℝ)/Real.sqrt 6
  let D := profileDegreeMass (r n) (n/2) (s n) / (poissonMeasure ((r n)^4/384)).real {⌊(r n : ℝ)^4/384⌋₊}
  let Q := (idealOrderMeasure (r n) (n/2) (s n)).real {x | (x.2 + x.1.1.1.1 + x.1.2 : ℤ) = h}
  let I := ∫ k, orderResidueMass (r n) (n/2) (s n) k h ∂subspaceRankLaw (n/2)
  let g := gaussianPDFReal 0 1 (((h : ℝ)-center n (r n))/((r n : ℝ)/Real.sqrt 24))
  have hd : 0 < d := by dsimp [d]; positivity
  have he : |D-1/4| < c := hden
  have hD : 1/8 ≤ D := by linarith [(abs_lt.mp he).1]
  have h₁ : |d*(D*Q-I)| ≤ c := by
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (idealOrder_mass_error hrn _ _ hsn h hRn (by omega)) hd.le).trans hscaled.le
  have h₂ : |d*I-g/2| ≤ c := (hloc h).le
  have h₃ : |(1/4-D)*g| ≤ c := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (gaussianPDFReal_nonneg ..)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (normal_density_le_one _)).trans he.le
  have hid : D*(d/2*Q-g) = (d*(D*Q-I)+(d*I-g/2))/2 + (1/4-D)*g := by ring
  have hb := abs_add_le ((d*(D*Q-I)+(d*I-g/2))/2) ((1/4-D)*g)
  rw [← hid, abs_mul, abs_of_pos (by linarith : 0 < D), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  have h₄ := mul_le_mul_of_nonneg_right hD (abs_nonneg (d/2*Q-g))
  have hσ : (r n : ℝ)/Real.sqrt 24 = d/2 := by
    dsimp [d]
    rw [show (24:ℝ) = 4*6 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by exact_mod_cast Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    ring
  change |((r n : ℝ)/Real.sqrt 24)*Q-g| < ε
  rw [hσ]
  linarith only [hb, abs_add_le (d*(D*Q-I)) (d*I-g/2), h₁, h₂, h₃, h₄, hcε, hc]

end Erdos1162
