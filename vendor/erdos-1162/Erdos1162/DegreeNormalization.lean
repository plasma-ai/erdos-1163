module

import Erdos1162.ConditionedLimit
import Erdos1162.DegreeMarginal
public import Erdos1162.Model
public import Erdos1162.PoissonMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Normalization of the degree-conditioned light count

For two event masses bounded by their respective positive totals, differences of at most `δ` between
the masses and between the totals give normalized masses within `2δ/a` of each other, with `a` the
first total (`normalized_mass_error`). For `r, ε > 0`, the light probability of a degree-two count
more than `ε r` from `r/2` is at most `1/(2ε²r)` (`light_count_tail_le`). If `r → ∞` and eventually
`s ≤ 1` and `R = r/2 + r²/3 + r⁴/96`, this tail probability conditioned on exact rank tends to zero
(`degree_light_count_tail_tendsto`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Erdos1162

/-- A uniform error for the numerator and the total mass gives a uniform error
for the probability after dividing by the total mass. -/
theorem normalized_mass_error {b a b₀ a₀ δ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hb₀ : 0 ≤ b₀) (hsub : b₀ ≤ a₀) (hb : |b - b₀| ≤ δ) (hden : |a - a₀| ≤ δ) :
    |b / a - b₀ / a₀| ≤ 2 * δ / a := by
  have hq : 0 ≤ b₀ / a₀ := div_nonneg hb₀ ha₀.le
  have hq' : b₀ / a₀ ≤ 1 := (div_le_one ha₀).2 hsub
  have hsplit : b / a - b₀ / a₀ = ((b - b₀) - (b₀ / a₀) * (a - a₀)) / a := by
    field_simp
    ring
  rw [hsplit, abs_div, abs_of_pos ha]
  apply div_le_div_of_nonneg_right _ ha.le
  calc
    _ ≤ |b - b₀| + |b₀ / a₀ * (a - a₀)| := abs_sub _ _
    _ ≤ δ + δ := by
      rw [abs_mul, abs_of_nonneg hq]
      exact add_le_add hb ((mul_le_mul_of_nonneg_right hq' (abs_nonneg _)).trans
        (by simpa using hden))
    _ = 2 * δ := by ring

private theorem poisson_absolute_tail_le (r : ℝ≥0) {d : ℝ} (hd : 0 < d) :
    (poissonMeasure r).real {k : ℕ | d < |(k : ℝ) - r|} ≤ (r : ℝ) / d ^ 2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := poissonMeasure r) (f := fun k : ℕ => ((k : ℝ) - r) ^ 2)
    (ae_of_all _ fun k => sq_nonneg _) (poisson_integrable_centered_sq r) (d ^ 2)
  rw [poisson_integral_centered_sq] at hm
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg d)).trans hm
  intro k hk
  change d < |(k : ℝ) - r| at hk
  change d ^ 2 ≤ ((k : ℝ) - r) ^ 2
  simpa only [sq_abs] using pow_le_pow_left₀ hd.le hk.le 2

/-- The degree-two orbit count is negligible on the scale of the saddle
parameter after subtracting its mean. -/
theorem light_count_tail_le {r : ℝ≥0} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    (lightMeasure r).real {x | ε * (r : ℝ) < |(x.2 : ℝ) - (r : ℝ) / 2|} ≤
      (1 / (2 * ε ^ 2)) / (r : ℝ) := by
  have hr' : 0 < (r : ℝ) := hr
  let s : Set ℕ := {k : ℕ | ε * (r : ℝ) < |(k : ℝ) - (r : ℝ) / 2|}
  have heq : {x : (ℕ × ℕ) × ℕ | ε * (r : ℝ) < |(x.2 : ℝ) - (r : ℝ) / 2|} =
      Set.univ ×ˢ s := by ext x; simp [s]
  rw [heq, lightMeasure, measureReal_prod_prod, probReal_univ, one_mul]
  calc
    _ ≤ (↑(r / 2 : ℝ≥0) : ℝ) / (ε * r) ^ 2 :=
      poisson_absolute_tail_le (r / 2) (mul_pos hε hr')
    _ = _ := by
      simp only [NNReal.coe_div, NNReal.coe_ofNat]
      field_simp

private theorem light_profile_joint_le {r : ℝ≥0} (hr : 0 < r) (R s : ℕ)
    (U : Set ((ℕ × ℕ) × ℕ)) :
    (profileMeasure r).real {p | p.1 ∈ U ∧ lightDegree s p.1 + 4 * p.2 = R} /
      (poissonMeasure (r ^ 4 / 384)).real {⌊(r : ℝ) ^ 4 / 384⌋₊} ≤ (lightMeasure r).real U := by
  let rate : ℝ≥0 := r ^ 4 / 384
  have hrate : 0 < rate := by dsimp [rate]; positivity
  change ((lightMeasure r).prod (poissonMeasure rate)).real _ /
    (poissonMeasure rate).real {⌊(rate : ℝ)⌋₊} ≤ _
  rw [degree_joint_eq_weight_integral (lightMeasure r) rate R
    (L := lightDegree s) Measurable.of_discrete MeasurableSet.of_discrete]
  calc
    _ ≤ ∫ _ in U, (1 : ℝ) ∂lightMeasure r :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => (poissonDegreeWeight_mem_Icc hrate _ _).1)
        (integrable_const 1) (ae_of_all _ fun _ => (poissonDegreeWeight_mem_Icc hrate _ _).2)
    _ = _ := by simp

/-- After conditioning on the exact rank, fluctuations of the degree-two orbit
count divided by the saddle parameter converge to zero in probability. -/
theorem degree_light_count_tail_tendsto {r : ℕ → ℝ≥0} {R s : ℕ → ℕ}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hs : ∀ᶠ n in atTop, s n ≤ 1)
    (hR : ∀ᶠ n in atTop, (R n : ℝ) = (r n : ℝ) / 2 + (r n : ℝ) ^ 2 / 3 + (r n : ℝ) ^ 4 / 96)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => profileFraction (r n) (R n) (s n)
      {p | ε * (r n : ℝ) < |(p.1.2 : ℝ) - (r n : ℝ) / 2|}) atTop (𝓝 0) := by
  let U (n : ℕ) : Set ((ℕ × ℕ) × ℕ) := {x | ε * (r n : ℝ) < |(x.2 : ℝ) - (r n : ℝ) / 2|}
  have hj : Tendsto (fun n => (profileMeasure (r n)).real
      {p | p.1 ∈ U n ∧ lightDegree (s n) p.1 + 4 * p.2 = R n} /
      (poissonMeasure ((r n) ^ 4 / 384)).real {⌊(r n : ℝ) ^ 4 / 384⌋₊}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg))
      ?_ (hr.const_div_atTop (1 / (2 * ε ^ 2)))
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    exact (light_profile_joint_le hn (R n) (s n) (U n)).trans
      (light_count_tail_le hn hε)
  have hquot := hj.div (degree_mass_tendsto hr hs hR) (by norm_num : (1 / 4 : ℝ) ≠ 0)
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  have hrate : 0 < (r n) ^ 4 / 384 := by
    have hn' : 0 < r n := hn
    positivity
  exact div_div_div_cancel_right₀ (poissonMeasure_real_singleton_pos _ hrate).ne' _ _

end Erdos1162
