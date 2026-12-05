module

public import Erdos1162.CdfPerturbation
public import Erdos1162.FinalAssembly
public import Erdos1163.Statement
public import Erdos1163.Transfer
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Gaussian limit for the exponent of two

Suppose that for every `n ≥ 2`, `r n > 0` and `⌊n/2⌋ = (r n)/2 + (r n)^2/3 + (r n)^4/96`. For a
uniform subgroup `H` of `S_n`, the exponent of two in `|H|`, after subtracting
`exponentCenter n (r n)` and dividing by `r n / √24`, converges in distribution to the standard
normal law (`uniform_subgroup_exponent_gaussian_of_saddle`). For orders satisfying `goodOrder`, the
exponent differs from the base-two logarithm of the order by at most `|log₂ 3|`.
-/

@[expose] public section

open Erdos1162 Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Erdos1163

private theorem exponent_log_bound {n m : ℕ} (h : goodOrder n m) :
    |(m.factorization 2 : ℝ) - Real.logb 2 m| ≤ |Real.logb 2 3| := by
  obtain ⟨k, hk⟩ := h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, one_mul] at hk
    rw [hk, Nat.factorization_pow_self Nat.prime_two, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [ite_eq_right hn] at hk
    rw [hk, Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0)
      (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      show (3 : ℕ).factorization 2 = 0 by simp [Nat.prime_three.factorization], zero_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      Real.logb_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : (2 : ℝ)^k ≠ 0),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [show (k : ℝ) - (Real.logb 2 3 + k) = -Real.logb 2 3 by ring, abs_neg]

/-- The exponent of two in the order of a uniformly chosen subgroup has a
standard normal limit after the same centering and scaling as the log order. -/
theorem uniform_subgroup_exponent_gaussian_of_saddle (r : ℕ → ℝ)
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (((Nat.card H).factorization 2 : ℝ) - exponentCenter n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  let G (n : ℕ) := Subgroup (Equiv.Perm (Fin n))
  let _ (n : ℕ) : MeasurableSpace (G n) := ⊤
  let μ (n : ℕ) : Measure (G n) := (Nat.card (G n) : ℝ≥0∞)⁻¹ • Measure.count
  let _ (n : ℕ) : IsFiniteMeasure (μ n) := by
    dsimp [μ]
    exact Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.card_pos.ne'))
  have hμ (n : ℕ) (P : G n → Prop) : (μ n).real {H | P H} = fraction n P := by
    change ((Nat.card (G n) : ℝ≥0∞)⁻¹ • Measure.count).real {H | P H} = fraction n P
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Measure.real, Measure.count_apply (by trivial), ← ENat.card_coe_set_eq,
      ENat.card_eq_coe_natCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
    exact (mul_comm _ _).trans (div_eq_mul_inv ..).symm
  let σ (n : ℕ) := r n / Real.sqrt 24
  let X (n : ℕ) (H : G n) := (Real.logb 2 (Nat.card H) - exponentCenter n (r n)) / σ n
  let Z (n : ℕ) (H : G n) := (((Nat.card H).factorization 2 : ℝ) - exponentCenter n (r n)) / σ n
  have hX (u : ℝ) : Tendsto (fun n => (μ n).real {H | X n H ≤ u}) atTop
      (𝓝 (((gaussianReal 0 1) (Set.Iic u)).toReal)) := by
    simpa only [hμ, X, σ, fraction, Erdos1162.fraction, exponentCenter, Erdos1162.center] using
      Erdos1162.subgroup_order_gaussian_proved r hpos hsaddle u
  have hbad : Tendsto (fun n => (μ n).real {H | ¬ goodOrder n (Nat.card H)}) atTop (𝓝 0) := by
    have hgood := uniform_subgroup_order_of_counting_asymptotic
      Erdos1162.subgroup_count_asymptotic_proved
    change Tendsto (fun n => fraction n (fun H => goodOrder n (Nat.card H))) atTop (𝓝 1) at hgood
    simp_rw [hμ]
    change Tendsto (fun n => uniformFraction (fun H : G n => ¬ goodOrder n (Nat.card H)))
      atTop (𝓝 0)
    simp_rw [uniformFraction_complement]
    change Tendsto (fun n => 1 - fraction n (fun H => goodOrder n (Nat.card H))) atTop (𝓝 0)
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hgood
  have hσ : Tendsto σ atTop atTop :=
    (tendsto_saddle_atTop hpos hsaddle).atTop_div_const (by positivity)
  have hXZ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => (μ n).real {H | ε < |Z n H - X n H|}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hbad
    filter_upwards [eventually_ge_atTop 2, hσ.eventually_ge_atTop (|Real.logb 2 3| / ε)]
      with n hn hscale
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro H hH hgood
    have hs : 0 < σ n := div_pos (hpos n hn) (by positivity)
    change ε < |Z n H - X n H| at hH
    have hbound : |Z n H - X n H| ≤ ε := by
      dsimp only [X, Z]
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hs]
      exact (div_le_iff₀ hs).2 ((exponent_log_bound hgood).trans (by
        simpa only [mul_comm] using (div_le_iff₀ hε).1 hscale))
    exact (not_lt_of_ge hbound) hH
  have ht := gaussian_cdf_of_small_perturbation μ X Z hX hXZ t
  change Tendsto (fun n => (μ n).real {H | Z n H ≤ t}) atTop _ at ht
  simpa only [hμ, Z, σ] using ht

end Erdos1163
