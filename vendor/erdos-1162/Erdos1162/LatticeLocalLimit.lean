module

public import Erdos1162.LatticeInversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Local limit theorem for lattice laws

Let `φ` be the standard normal density, with Fourier transform `gaussianKernel t = exp(-t²/2)`. For
an integer-valued random variable `X`, center `m` and scale `d > 0`, `lattice_atom_gaussian_bound`
bounds `2π|d·P(X=k) - φ((k-m)/d)|` by the `L¹` distance from the characteristic function of
`(X-m)/d`, truncated to `[-πd,πd]`, to `gaussianKernel`. For `d → ∞`, pointwise convergence to
`gaussianKernel` and a common integrable bound on these intervals eventually give convergence of the
atom estimates uniformly over all integers `k` (`lattice_local_limit_of_fourier`).
-/

@[expose] public section

open Complex Real MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Erdos1162

/-- Fourier transform of the standard normal density in angular frequency. -/
noncomputable def gaussianKernel (t : ℝ) : ℂ := ↑(Real.exp (-t ^ 2 / 2))

private noncomputable def phase (x t : ℝ) := Complex.exp (I * t * (-x : ℝ))

private theorem phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

private theorem gaussianKernel_integrable : Integrable gaussianKernel := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).ofReal (𝕜 := ℂ)
  convert h using 2 with t
  unfold gaussianKernel
  congr 2
  ring

private theorem gaussianKernel_inversion (x : ℝ) :
    ∫ t, gaussianKernel t * phase x t = ↑(2 * π * gaussianPDFReal 0 1 x) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) (t := -x)
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)] at h
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, zero_sub, one_mul] at h ⊢
  have he (t : ℝ) : Complex.exp (↑(-x) * ↑t * I) = phase x t := by
    congr 1
    ring
  simp_rw [he, mul_assoc] at h
  rw [integral_const_mul] at h
  have hs : (Real.sqrt (2 * π) : ℂ) ^ 2 = 2 * π := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * π)
  change _ = (2 * (π : ℂ)) * (↑(Real.sqrt (2 * π))⁻¹ * ↑(Real.exp (-(x ^ 2) / 2)))
  rw [← hs]
  simp only [Complex.ofReal_inv] at h
  have hn : (Real.sqrt (2 * π) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (by positivity : 0 < Real.sqrt (2 * π)))
  have hx : Complex.exp (-(((-x : ℝ) : ℂ) ^ 2 / 2)) = ↑(Real.exp (-(x ^ 2) / 2)) := by
    push_cast
    congr 1
    ring
  change ((Real.sqrt (2 * π) : ℂ)⁻¹) * (∫ t, gaussianKernel t * phase x t) = _ at h
  rw [← hx]
  simp only [Complex.ofReal_inv] at *
  field_simp [hn] at h ⊢
  linear_combination h

/-- The L¹ distance between Fourier kernels controls every point probability
with the same error, including lattice points that vary with the distribution. -/
theorem lattice_atom_gaussian_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℤ) (hX : Measurable X)
    (m d : ℝ) (hd : 0 < d) (k : ℤ) :
    let ν := μ.map (fun x => ((X x : ℝ) - m) / d)
    let K := (Set.Ioc (-(π * d)) (π * d)).indicator (charFun ν)
    2 * π * |d * μ.real {x | X x = k} - gaussianPDFReal 0 1 (((k : ℝ) - m) / d)| ≤
      ∫ t, ‖K t - gaussianKernel t‖ := by
  intro ν K
  let x := ((k : ℝ) - m) / d
  let B := Set.Ioc (-(π * d)) (π * d)
  have hK : Integrable K := ((continuous_charFun (μ := ν)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hphase (f : ℝ → ℂ) (hf : Integrable f) : Integrable (fun t => f t * phase x t) := by
    have hm : Continuous (phase x) := by unfold phase; fun_prop
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    filter_upwards with t
    change ‖f t * phase x t‖ ≤ ‖f t‖
    rw [norm_mul, phase_norm, mul_one]
  have hi : ∫ t, K t * phase x t = ↑(2 * π * d * μ.real {x | X x = k}) := by
    rw [← lattice_atom_inversion μ X hX m d hd k, intervalIntegral.integral_of_le (by linarith [mul_pos Real.pi_pos hd])]
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    change B.indicator (charFun ν) t * phase x t = B.indicator _ t
    by_cases ht : t ∈ B
    · simp only [Set.indicator_of_mem ht]
      apply congrArg (charFun ν t * ·)
      apply congrArg Complex.exp
      dsimp [x]
      push_cast
      ring
    · simp [ht]
  have hg := gaussianKernel_inversion x
  have he := norm_integral_le_integral_norm (μ := volume) (fun t => K t * phase x t - gaussianKernel t * phase x t)
  rw [integral_sub (hphase K hK) (hphase _ gaussianKernel_integrable), hi, hg] at he
  simp_rw [← sub_mul, norm_mul, phase_norm, mul_one] at he
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
  have hrewrite : 2 * π * d * μ.real {x | X x = k} - 2 * π * gaussianPDFReal 0 1 x =
      (2 * π) * (d * μ.real {x | X x = k} - gaussianPDFReal 0 1 x) := by ring
  rwa [hrewrite, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)] at he

/-- Pointwise Gaussian convergence and an integrable bound on the expanding
Fourier interval give a local limit uniform over all integer atoms. -/
theorem lattice_local_limit_of_fourier {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (X : Ω → ℤ) (hX : Measurable X)
    (m d : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (ν : ℕ → Measure ℝ) (hν : ∀ n, ν n = (μ n).map (fun x => ((X x : ℝ) - m n) / d n))
    (hlim : ∀ t, Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (gaussianKernel t)))
    {bound : ℝ → ℝ} (hb : Integrable bound) (hpos : ∀ t, 0 ≤ bound t)
    (hbound : ∀ᶠ n in atTop, ∀ t ∈ Set.Ioc (-(π * d n)) (π * d n), ‖charFun (ν n) t‖ ≤ bound t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ, |d n * (μ n).real {x | X x = k} -
      gaussianPDFReal 0 1 (((k : ℝ) - m n) / d n)| < ε := by
  let B (n : ℕ) := Set.Ioc (-(π * d n)) (π * d n)
  let K (n : ℕ) := (B n).indicator (charFun (ν n))
  let F (n : ℕ) (t : ℝ) := ‖K n t - gaussianKernel t‖
  have hg : Continuous gaussianKernel := by unfold gaussianKernel; fun_prop
  let (n : ℕ) : IsFiniteMeasure (ν n) := by rw [hν]; infer_instance
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (((continuous_charFun (μ := ν n)).aestronglyMeasurable.indicator measurableSet_Ioc).sub hg.aestronglyMeasurable).norm
  have major := hb.add gaussianKernel_integrable.norm
  have he : Tendsto (fun n => ∫ t, F n t) atTop (𝓝 0) := by
    rw [← (integral_zero ℝ ℝ (μ := volume))]
    refine tendsto_integral_filter_of_dominated_convergence (fun t => bound t + ‖gaussianKernel t‖)
      (.of_forall hmeas) ?_ major ?_
    · filter_upwards [hbound] with n hn
      exact ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        apply (norm_sub_le ..).trans
        apply add_le_add_left
        by_cases ht : t ∈ B n
        · simpa [K, ht] using hn t ht
        · simpa [K, ht] using hpos t
    · apply ae_of_all
      intro t
      have hw := (hd.const_mul_atTop Real.pi_pos).eventually_gt_atTop |t|
      have hk : Tendsto (fun n => K n t) atTop (𝓝 (gaussianKernel t)) := by
        apply (hlim t).congr'
        filter_upwards [hw] with n hn
        have ht : t ∈ B n := ⟨by linarith [neg_le_abs t], (le_abs_self t).trans hn.le⟩
        simp [K, ht]
      simpa [F] using (hk.sub (tendsto_const_nhds (x := gaussianKernel t))).norm
  intro ε hε
  filter_upwards [he.eventually_lt_const (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hε),
    hd.eventually_gt_atTop 0] with n hn hd'
  intro k
  have h := lattice_atom_gaussian_bound (μ n) X hX (m n) (d n) hd' k
  rw [← hν n] at h
  exact lt_of_mul_lt_mul_left (h.trans_lt hn) (by positivity : 0 ≤ 2 * Real.pi)

end Erdos1162
