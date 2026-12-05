module

public import Erdos1162.LatticeLocalLimit
public import Erdos1162.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local limit for the difference of degree-four orbit counts

`poisson_difference_local_limit` is a uniform local central limit theorem for the two independent
degree-four orbit counts of `pairMeasure r`: as `r → ∞`, `(r/√6)·P(p₁ - p₂ = k)` is eventually
within any `ε > 0` of the standard normal density at `(k - r²/12)/(r/√6)`, uniformly over all
integers `k`. The Fourier input bounds the characteristic function of
`standardizedPoissonDifference r` by `exp(-(2/π²)t²)` for `|t| ≤ π r/√6`.
-/

public section

open Complex Real MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace Erdos1162

private theorem cos_gap {u : ℝ} (hu : |u| ≤ π) :
    2 * u ^ 2 / π ^ 2 ≤ 1 - Real.cos u := by
  have h := Real.mul_abs_le_abs_sin (x := u / 2) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / π * |u / 2|) h 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul_eq_one_sub]
  field_simp at hsq ⊢
  nlinarith only [hsq]

private theorem poisson_difference_fourier_bound (r t : ℝ) (hr : 0 < r)
    (ht : |t| ≤ π * (r / Real.sqrt 6)) :
    ‖charFun (standardizedPoissonDifference r : Measure ℝ) t‖ ≤
      Real.exp (-(2 / π ^ 2) * t ^ 2) := by
  let d := r / Real.sqrt 6
  let u := t / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hu : |u| ≤ π := by simpa [u, abs_div, abs_of_pos hd, div_le_iff₀ hd] using ht
  have hsq : r ^ 2 / 6 = d ^ 2 := by
    dsimp [d]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hdu : d * u = t := by dsimp [u]; field_simp
  have hrpow := mul_le_mul_of_nonneg_left (cos_gap hu) (sq_nonneg d)
  rw [charFun_standardizedPoissonDifference, Complex.norm_exp, Real.exp_le_exp]
  have hp : (Complex.exp (I * (u : ℂ))).re = Real.cos u := by rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hm : (Complex.exp (-(I * (u : ℂ)))).re = Real.cos u := by
    rw [mul_comm I, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  dsimp only [u, d] at hp hm
  simp only [Complex.add_re, Complex.sub_re, hp, hm,
    Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, one_mul, sub_zero, add_zero]
  change r ^ 2 / 8 * (Real.cos u - 1) + r ^ 2 / 24 * (Real.cos u - 1) ≤ _
  calc
    _ = -(d ^ 2 * (1 - Real.cos u)) := by rw [← hsq]; ring
    _ ≤ -(d ^ 2 * (2 * u ^ 2 / π ^ 2)) := neg_le_neg hrpow
    _ = _ := by rw [← hdu]; ring

/-- Uniform local central limit for the difference of the two independent
degree-four orbit counts, at every integer including moving tail points. -/
theorem poisson_difference_local_limit (r : ℕ → ℝ≥0) (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
      |((r n : ℝ) / Real.sqrt 6) * (pairMeasure (r n)).real {p | (p.1 : ℤ) - p.2 = k} -
        gaussianPDFReal 0 1 (((k : ℝ) - (r n : ℝ) ^ 2 / 12) / ((r n : ℝ) / Real.sqrt 6))| < ε := by
  let ν (n : ℕ) : Measure ℝ := standardizedPoissonDifference (r n)
  apply lattice_local_limit_of_fourier (fun n => pairMeasure (r n)) (fun p => (p.1 : ℤ) - p.2)
    .of_discrete _ _ (hr.atTop_div_const (by positivity)) ν
  · intro n
    change (pairMeasure (r n)).map (fun p => ((p.1 : ℝ) - p.2 - (r n : ℝ) ^ 2 / 12) / ((r n : ℝ) / Real.sqrt 6)) = _
    simp only [Int.cast_sub, Int.cast_natCast]
  · intro t
    have h := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
      (standardizedPoissonDifference_tendsto _ hr)) t
    simpa [ν, charFun_gaussianReal, gaussianKernel, neg_div] using h
  · exact integrable_exp_neg_mul_sq (by positivity : 0 < 2 / π ^ 2)
  · exact fun t => (Real.exp_pos _).le
  · filter_upwards [hr.eventually_gt_atTop 0] with n hn
    intro t ht
    apply poisson_difference_fourier_bound _ _ hn
    exact abs_le.mpr ⟨ht.1.le, ht.2⟩

end Erdos1162
