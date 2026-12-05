module

public import Erdos1162.LightMoments
public import Erdos1162.DegreeMarginal
public import Erdos1162.PoissonLimit
public import Erdos1162.PoissonResidues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Gaussian limit conditioned on the exact total rank

Suppose `r → ∞` and eventually `s ≤ 1` and `R = r/2 + r²/3 + r⁴/96`. If events in the two
degree-four counts have unconditioned probabilities tending to `y`, then `degree_pair_event_tendsto`
shows that their joint probabilities with rank `R`, divided by the modal heavy-coordinate
probability, tend to `y/4`, with limit `1/4` for the rank mass alone. `profileFluctuation_cdf` gives
the standard Gaussian limit for the standardized difference of the dihedral and Klein-four counts
conditional on rank `R`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Erdos1162

private theorem residue_event (r : ℝ≥0) (R s : ℕ) (u : Set (ℕ × ℕ)) :
    |(lightMeasure r).real {x | x.1 ∈ u ∧ lightDegree s x % 4 = R % 4} -
      (pairMeasure r).real u / 4| ≤ 3 / 4 * Real.exp (-(r : ℝ) / 2) := by
  let j (p : ℕ × ℕ) : Fin 4 := ⟨(R % 4 + (4 - (2 * (p.1 + p.2) + s) % 4)) % 4,
    Nat.mod_lt _ (by decide)⟩
  have hj : {x : (ℕ × ℕ) × ℕ | x.1 ∈ u ∧ lightDegree s x % 4 = R % 4} =
      {x | x.1 ∈ u ∧ x.2 % 4 = (j x.1).val} := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro _
    dsimp [j, lightDegree]
    omega
  rw [hj]
  have hb := poisson_residue_four_prod_bound (pairMeasure r) (r / 2)
    (s := u) .of_discrete j .of_discrete
  have hμ : (pairMeasure r).real u ≤ 1 := measureReal_le_one
  push_cast at hb
  calc
    _ ≤ _ := hb
    _ ≤ _ := by
      rw [neg_div]
      exact mul_le_of_le_one_right (by positivity) hμ

private theorem residue_event_tendsto {r : ℕ → ℝ≥0} (R s : ℕ → ℕ) (u : ℕ → Set (ℕ × ℕ))
    {y : ℝ} (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hu : Tendsto (fun n => (pairMeasure (r n)).real (u n)) atTop (𝓝 y)) :
    Tendsto (fun n => (lightMeasure (r n)).real
      {x | x.1 ∈ u n ∧ lightDegree (s n) x % 4 = R n % 4}) atTop (𝓝 (y / 4)) := by
  apply (hu.div_const 4).congr_dist
  have hdecay : Tendsto (fun n => 3 / 4 * Real.exp (-(r n : ℝ) / 2)) atTop (𝓝 0) := by
    have hd := (tendsto_neg_atTop_atBot.comp ((tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)).comp hr))
    simpa [Function.comp_def, neg_div] using (Real.tendsto_exp_atBot.comp hd).const_mul (3/4:ℝ)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by simpa [Real.dist_eq, abs_sub_comm] using residue_event (r n) (R n) (s n) (u n)) hdecay

private theorem pairFluctuation_cdf {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) (t : ℝ) :
    Tendsto (fun n => (pairMeasure (r n)).real {p | pairFluctuation (r n) p ≤ t}) atTop
      (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  apply (standardizedPoissonDifference_cdf _ hr t).congr
  intro n
  let q := r n
  have heq : (standardizedPoissonDifference (q : ℝ) : Measure ℝ) =
      (pairMeasure q).map (pairFluctuation q) := by
    unfold standardizedPoissonDifference pairMeasure pairFluctuation
    congr 4
  change ((standardizedPoissonDifference (q : ℝ) : Measure ℝ) (Set.Iic t)).toReal = _
  rw [heq, Measure.map_apply (Measurable.of_discrete (f := pairFluctuation q)) measurableSet_Iic]
  rfl

private theorem heavy_error_tendsto {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) :
    Tendsto (fun n => ((8 * (1 + (r n : ℝ)^2))/8 + 2) / ((r n : ℝ)^4/384))
      atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp hr
  have hs := ((hi.pow 2).const_mul 384).add ((hi.pow 4).const_mul 1152)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  change 384 * ((r n : ℝ)⁻¹) ^ 2 + 1152 * ((r n : ℝ)⁻¹) ^ 4 = _
  field_simp [ne_of_gt hn]
  ring

/-- After division by the modal heavy-coordinate probability, a rank-restricted
event in the two degree-four counts has asymptotically one quarter of its
unconditioned probability. The odd marker may vary with the rank. -/
theorem degree_pair_event_tendsto {r : ℕ → ℝ≥0} {R s : ℕ → ℕ}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hs : ∀ᶠ n in atTop, s n ≤ 1)
    (hR : ∀ᶠ n in atTop, (R n : ℝ) = (r n : ℝ) / 2 + (r n : ℝ)^2 / 3 + (r n : ℝ)^4 / 96)
    (u : ℕ → Set (ℕ × ℕ)) {y : ℝ} (hu : Tendsto (fun n => (pairMeasure (r n)).real (u n))
      atTop (𝓝 y)) :
    Tendsto (fun n => (profileMeasure (r n)).real
      {p | p.1.1 ∈ u n ∧ lightDegree (s n) p.1 + 4 * p.2 = R n} /
      (poissonMeasure ((r n)^4/384)).real {⌊(r n : ℝ)^4/384⌋₊}) atTop (𝓝 (y / 4)) := by
  apply (residue_event_tendsto R s u hr hu).congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (heavy_error_tendsto hr)
  filter_upwards [hs, hR, hr.eventually_gt_atTop 0] with n hsn hRn hpos
  let rateE := (r n)^4 / 384
  have hrate : (rateE : ℝ) = (r n : ℝ)^4/384 := by simp [rateE]
  have hrate_pos : 0 < rateE := by
    change 0 < (r n)^4 / 384
    have : 0 < r n := hpos
    positivity
  have hmean : (R n : ℝ) - 4 * rateE = (r n : ℝ) / 2 + (r n : ℝ)^2 / 3 := by
    rw [hRn, hrate]
    ring
  have hi := lightDegree_sq_integrable (r n) (s n)
  rw [← hmean] at hi
  have hb := degree_marginal_bound (lightMeasure (r n)) (lightDegree (s n))
    {x | x.1 ∈ u n} (R n) hrate_pos .of_discrete .of_discrete hi
  rw [hmean, hrate] at hb
  rw [Real.dist_eq, abs_sub_comm]
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [lightDegree_second_moment_bound (r n) (s n) hsn]

/-- The probability of the required rank is asymptotic to one quarter of
the modal mass of the heavy Poisson count. -/
theorem degree_mass_tendsto {r : ℕ → ℝ≥0} {R s : ℕ → ℕ}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hs : ∀ᶠ n in atTop, s n ≤ 1)
    (hR : ∀ᶠ n in atTop, (R n : ℝ) = (r n : ℝ) / 2 + (r n : ℝ)^2 / 3 + (r n : ℝ)^4 / 96) :
    Tendsto (fun n => (profileMeasure (r n)).real {p | lightDegree (s n) p.1 + 4*p.2 = R n} /
      (poissonMeasure ((r n)^4/384)).real {⌊(r n : ℝ)^4/384⌋₊}) atTop (𝓝 (1 / 4)) := by
  simpa only [Set.mem_univ, true_and] using degree_pair_event_tendsto hr hs hR
    (fun _ => Set.univ) (y := 1) (by simp)

/-- The standardized difference of the dihedral and Klein-four counts converges
to the standard Gaussian after conditioning on the exact total rank. -/
theorem profileFluctuation_cdf {r : ℕ → ℝ≥0} {R s : ℕ → ℕ}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hs : ∀ᶠ n in atTop, s n ≤ 1)
    (hR : ∀ᶠ n in atTop, (R n : ℝ) = (r n : ℝ) / 2 + (r n : ℝ)^2 / 3 + (r n : ℝ)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => profileFraction (r n) (R n) (s n) {p | pairFluctuation (r n) p.1.1 ≤ t})
      atTop (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  have hnum := degree_pair_event_tendsto hr hs hR (fun n => {x | pairFluctuation (r n) x ≤ t})
    (pairFluctuation_cdf hr t)
  have hquot := hnum.div (degree_mass_tendsto hr hs hR) (by norm_num)
  rw [div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0), div_one] at hquot
  apply hquot.congr'
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  have hpos : 0 < r n := hn
  have hrate : 0 < (r n)^4 / 384 := by positivity
  apply div_div_div_cancel_right₀ (poissonMeasure_real_singleton_pos _ hrate).ne'

end Erdos1162
