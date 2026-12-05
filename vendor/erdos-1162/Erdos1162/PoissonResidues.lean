module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Residues of Poisson counts modulo four

For a Poisson count of rate `r`, `poisson_residue_four_bound` bounds the absolute error from `1/4`
in each residue probability modulo four by `(3/4)e^{-r}`. Equidistribution holds even for a varying
residue (`poisson_residue_four_tendsto`). For an independent coordinate with finite measure `μ`,
measurable event `s` and measurable residue choice `j(x)`, `poisson_residue_four_prod_bound` bounds
the absolute difference between the joint mass of `x ∈ s` with matching residue and `μ(s)/4` by
`(3/4)e^{-r} μ(s)`.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

private theorem poisson_fourier_mode (r : ℝ≥0) (z : ℂ) (k : ℕ) :
    ∫ n, z ^ (n + k) ∂poissonMeasure r =
      z ^ k * Complex.exp ((r : ℂ) * (z - 1)) := by
  simp_rw [pow_add, mul_comm (z ^ _ : ℂ) (z ^ k)]
  rw [integral_const_mul, integral_poissonMeasure]
  congr 1
  calc
    ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) • z ^ n =
        ∑' n : ℕ, (Real.exp (-(r : ℝ)) : ℂ) * (((r : ℂ) * z) ^ n / n.factorial) := by
      congr with n
      rw [Complex.real_smul, mul_pow]
      push_cast
      ring
    _ = (Real.exp (-(r : ℝ)) : ℂ) * Complex.exp ((r : ℂ) * z) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
        exp_eq_exp_ℂ]
    _ = _ := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf

private theorem integrable_poisson_mode (r : ℝ≥0) {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    Integrable (fun n : ℕ => z ^ (n + k)) (poissonMeasure r) := by
  simpa [integrable_poissonMeasure_iff, norm_pow, hz] using (hasSum_one_poissonMeasure r).summable

private theorem fourier_indicator (j : Fin 4) (n : ℕ) :
    (if n % 4 = j.val then (4 : ℂ) else 0) =
      1 + I ^ (n + (4 - j.val)) + (-1 : ℂ) ^ (n + (4 - j.val)) +
        (-I) ^ (n + (4 - j.val)) := by
  simp only [pow_add]
  rw [pow_eq_pow_mod n (show I ^ 4 = 1 by norm_num [pow_succ]),
    pow_eq_pow_mod n (show (-1 : ℂ) ^ 4 = 1 by norm_num),
    pow_eq_pow_mod n (show (-I) ^ 4 = 1 by norm_num [pow_succ])]
  generalize hm : n % 4 = m
  have hm' : m < 4 := hm ▸ Nat.mod_lt n (by decide)
  interval_cases m <;> fin_cases j <;> norm_num [pow_succ]

private theorem norm_poisson_fourier_mode_le (r : ℝ≥0) {z : ℂ} (hz : ‖z‖ = 1)
    (hre : z.re ≤ 0) (k : ℕ) :
    ‖z ^ k * Complex.exp ((r : ℂ) * (z - 1))‖ ≤ Real.exp (-(r : ℝ)) := by
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg hre]

/-- The Poisson probability of each residue modulo four is within
three quarters of an exponentially decaying term of its uniform mass. -/
theorem poisson_residue_four_bound (r : ℝ≥0) (j : Fin 4) :
    |(poissonMeasure r).real {n : ℕ | n % 4 = j.val} - 1 / 4| ≤
      3 / 4 * Real.exp (-(r : ℝ)) := by
  let k := 4 - j.val
  let f (z : ℂ) := z ^ k * Complex.exp ((r : ℂ) * (z - 1))
  have hfour : ((poissonMeasure r).real {n : ℕ | n % 4 = j.val} : ℂ) * 4 =
      1 + f I + f (-1) + f (-I) := by
    calc
      _ = ∫ n, Set.indicator {m : ℕ | m % 4 = j.val} (fun _ => (4 : ℂ)) n
            ∂poissonMeasure r := by
        rw [integral_indicator_const _ .of_discrete, Complex.real_smul]
      _ = ∫ n : ℕ, 1 + I ^ (n + k) + (-1 : ℂ) ^ (n + k) + (-I) ^ (n + k)
            ∂poissonMeasure r := by
        congr with n
        have hmem : (n ∈ {m : ℕ | m % 4 = j.val}) = (n % 4 = j.val) := rfl
        simpa only [Set.indicator_apply, hmem, k] using fourier_indicator j n
      _ = _ := by
        have h₀ := integrable_const (μ := poissonMeasure r) (1 : ℂ)
        have h₁ := integrable_poisson_mode r (z := I) (by simp) k
        have h₂ := integrable_poisson_mode r (z := -1) (by simp) k
        have h₃ := integrable_poisson_mode r (z := -I) (by simp) k
        rw [integral_add ((h₀.fun_add h₁).fun_add h₂) h₃, integral_add (h₀.fun_add h₁) h₂,
          integral_add h₀ h₁, integral_const, probReal_univ, one_smul]
        simp only [f, poisson_fourier_mode]
  have hdiff : (((poissonMeasure r).real {n : ℕ | n % 4 = j.val}) * 4 - 1 : ℂ) =
      f I + f (-1) + f (-I) := by linear_combination hfour
  have hb : ‖f I + f (-1) + f (-I)‖ ≤ 3 * Real.exp (-(r : ℝ)) := by
    linarith [norm_add_le (f I + f (-1)) (f (-I)), norm_add_le (f I) (f (-1)),
      norm_poisson_fourier_mode_le r (z := I) (by simp) (by simp) k,
      norm_poisson_fourier_mode_le r (z := -1) (by simp) (by simp) k,
      norm_poisson_fourier_mode_le r (z := -I) (by simp) (by simp) k]
  rw [← hdiff] at hb
  have hcast (p : ℝ) : ‖((p : ℂ) * 4 - 1)‖ = 4 * |p - 1 / 4| := by
    rw [show (p : ℂ) * 4 - 1 = ((4 * (p - 1 / 4) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num
  rw [hcast] at hb
  linarith

/-- Equidistribution holds even when the target residue varies with the rate. -/
theorem poisson_residue_four_tendsto {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0}
    (hr : Tendsto (fun i => (r i : ℝ)) l atTop) (j : ι → Fin 4) :
    Tendsto (fun i => (poissonMeasure (r i)).real {n : ℕ | n % 4 = (j i).val})
      l (nhds (1 / 4)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ => dist_nonneg) (fun i => poisson_residue_four_bound (r i) (j i))
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr)).const_mul (3 / 4)

/-- For an independent Poisson count, the same relative error bound holds
on every event in the other coordinates, even when they select the residue. -/
theorem poisson_residue_four_prod_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (r : ℝ≥0) {s : Set Ω} (hs : MeasurableSet s)
    (j : Ω → Fin 4) (hj : Measurable j) :
    |(μ.prod (poissonMeasure r)).real {p : Ω × ℕ | p.1 ∈ s ∧ p.2 % 4 = (j p.1).val} -
      μ.real s / 4| ≤ (3 / 4 * Real.exp (-(r : ℝ))) * μ.real s := by
  classical
  let B := {p : Ω × ℕ | p.1 ∈ s ∧ p.2 % 4 = (j p.1).val}
  let q (i : Fin 4) := (poissonMeasure r).real {n : ℕ | n % 4 = i.val}
  have hB : MeasurableSet B := by
    apply (hs.preimage measurable_fst).inter
    exact measurableSet_eq_fun ((Measurable.of_discrete (f := fun n : ℕ => n % 4)).comp measurable_snd)
      ((Measurable.of_discrete (f := Fin.val)).comp (hj.comp measurable_fst))
  have hprod : (μ.prod (poissonMeasure r)).real B = ∫ a in s, q (j a) ∂μ := by
    rw [← integral_indicator_one hB]
    erw [integral_prod _ ((integrable_const (1 : ℝ)).indicator hB)]
    rw [← integral_indicator hs]
    congr with a
    by_cases ha : a ∈ s
    · simp only [Set.indicator_of_mem ha, q]
      rw [← integral_indicator_one (μ := poissonMeasure r)
        (s := {n : ℕ | n % 4 = (j a).val}) .of_discrete]
      congr with n
      simp [B, Set.indicator_apply, ha]
    · simp [B, ha]
  have hq : Integrable (fun a => q (j a)) μ :=
    (Integrable.of_finite (f := q) (μ := μ.map j)).comp_measurable hj
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := μ)
    (f := fun a => q (j a) - 1 / 4) (measure_lt_top μ s)
    (fun a _ => poisson_residue_four_bound r (j a))
  rw [integral_sub hq.integrableOn (integrable_const _), setIntegral_const,
    smul_eq_mul, Real.norm_eq_abs] at hnorm
  change |(μ.prod (poissonMeasure r)).real B - μ.real s / 4| ≤ _
  rw [hprod]
  simpa only [div_eq_mul_inv, one_mul] using hnorm

end Erdos1162
