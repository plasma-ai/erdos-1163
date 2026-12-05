module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Gaussian limits under small perturbations

`gaussian_cdf_of_small_perturbation` shows, for finite measures `μ n`, that if the distribution
functions of `X n` converge pointwise to the standard normal distribution function and `Z n - X n`
tends to zero in probability, then the distribution functions of `Z n` converge to the standard
normal one as well.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Erdos1162

private theorem gaussian_cdf_continuousAt (t : ℝ) :
    ContinuousAt (fun x : ℝ => (gaussianReal 0 1).real (Iic x)) t := by
  have h := (integrable_const (μ := gaussianReal 0 1) (1 : ℝ)).integrableOn
    (s := Iic (t + 1))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at h ⊢
  have hc := h.continuousOn_Iic_primitive_Iic.continuousAt
    (Iic_mem_nhds (show t < t + 1 by linarith))
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using hc

private theorem cdf_le_shift_add_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Z : Ω → ℝ) (t ε : ℝ) :
    μ.real {w | X w ≤ t} ≤ μ.real {w | Z w ≤ t + ε} + μ.real {w | ε < |Z w - X w|} := by
  refine (measureReal_mono (s₂ := {w | Z w ≤ t + ε} ∪ {w | ε < |Z w - X w|}) ?_).trans
    (measureReal_union_le _ _)
  intro w hw
  change Z w ≤ t + ε ∨ ε < |Z w - X w|
  change X w ≤ t at hw
  by_cases h : ε < |Z w - X w|
  · exact Or.inr h
  · exact Or.inl (by linarith [(le_abs_self (Z w - X w)).trans (le_of_not_gt h)])

/-- Adding a term that converges to zero in probability preserves convergence
of the cumulative probabilities to the standard normal law. -/
theorem gaussian_cdf_of_small_perturbation {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X Z : (n : ℕ) → Ω n → ℝ)
    (hX : ∀ t : ℝ, Tendsto (fun n => ((μ n) {w | X n w ≤ t}).toReal) atTop
      (𝓝 (((gaussianReal 0 1) (Iic t)).toReal)))
    (hXZ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((μ n) {w | ε < |Z n w - X n w|}).toReal)
      atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ((μ n) {w | Z n w ≤ t}).toReal) atTop
      (𝓝 (((gaussianReal 0 1) (Iic t)).toReal)) := by
  let G (x : ℝ) := (gaussianReal 0 1).real (Iic x)
  have ht : ContinuousAt G t := gaussian_cdf_continuousAt t
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have he : ∀ᶠ u in 𝓝[<] t, a < G u := ((tendsto_order.1 ht.tendsto).1 a ha).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hau, hut⟩ := (he.and self_mem_nhdsWithin).exists
    have hu : 0 < t - u := sub_pos.mpr hut
    have hL := (hX u).sub (hXZ (t-u) hu)
    rw [sub_zero] at hL
    filter_upwards [(tendsto_order.1 hL).1 a hau] with n hn
    have h := cdf_le_shift_add_error (μ n) (X n) (Z n) u (t - u)
    rw [add_sub_cancel] at h
    exact hn.trans_le (sub_le_iff_le_add.mpr h)
  · have he : ∀ᶠ u in 𝓝[>] t, G u < b := ((tendsto_order.1 ht.tendsto).2 b hb).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hub, htu⟩ := (he.and self_mem_nhdsWithin).exists
    have hu : 0 < u - t := sub_pos.mpr htu
    have hL := (hX u).add (hXZ (u-t) hu)
    rw [add_zero] at hL
    filter_upwards [(tendsto_order.1 hL).2 b hub] with n hn
    have h := cdf_le_shift_add_error (μ n) (Z n) (X n) t (u - t)
    simp only [add_sub_cancel, abs_sub_comm (X n _) (Z n _)] at h
    exact h.trans_lt hn

end Erdos1162
