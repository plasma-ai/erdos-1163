module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal exponentials of the profile series

For real power series `p` and `q` with zero constant terms, `exp_subst_add` gives
`exp(p + q) = exp(p) exp(q)`. For every positive integer `k`, `expand_rescale_exp` identifies the
`k`-fold expansion of the exponential rescaled by `a` with `exp(a X^k)`. The four orbit-type
exponentials multiply to `exp(X/2 + X²/6 + X⁴/384)`, with the two rank-two types contributing
`1/8 + 1/24 = 1/6` (`profile_exponential_product`).
-/

public section

open PowerSeries

namespace Erdos1162

private theorem constantCoeff_exp_subst {p : PowerSeries ℝ} (hp : constantCoeff p = 0) :
    constantCoeff ((exp ℝ).subst p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (HasSubst.of_constantCoeff_zero' hp),
    finsum_eq_single _ 0]
  · simp
  · intro k hk
    rw [coeff_zero_eq_constantCoeff, map_pow, hp, zero_pow hk, smul_zero]

private theorem eq_of_logarithmic_derivative {f g a : PowerSeries ℝ}
    (hf : PowerSeries.derivative (R := ℝ) f = f * a) (hg : PowerSeries.derivative (R := ℝ) g = g * a)
    (h₀ : constantCoeff f = constantCoeff g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h₀
    | succ k =>
      have hc : coeff k (f * a) = coeff k (g * a) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl ?_
        rintro ⟨i, j⟩ hij
        have he : i + j = k := Finset.mem_antidiagonal.mp hij
        rw [ih i (by omega)]
      rw [← hf, ← hg, coeff_derivative, coeff_derivative] at hc
      exact mul_right_cancel₀ (by positivity) hc

/-- Substituting a sum of series without constant terms into the exponential
multiplies their formal exponentials. -/
theorem exp_subst_add {p q : PowerSeries ℝ}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    (exp ℝ).subst (p + q) = (exp ℝ).subst p * (exp ℝ).subst q := by
  have hpq : constantCoeff (p + q) = 0 := by simp [hp, hq]
  apply eq_of_logarithmic_derivative (a := PowerSeries.derivative (R := ℝ) (p + q))
  · rw [@derivative_subst ℝ _ _ _ (HasSubst.of_constantCoeff_zero' hpq), derivative_exp]
  · rw [Derivation.leibniz, @derivative_subst ℝ _ _ _ (HasSubst.of_constantCoeff_zero' hp),
      @derivative_subst ℝ _ _ _ (HasSubst.of_constantCoeff_zero' hq), derivative_exp, map_add]
    simp only [smul_eq_mul]
    ring
  · simp [constantCoeff_exp_subst, hp, hq, hpq]

/-- Expansion replaces the scaled argument of an exponential by the corresponding monomial. -/
theorem expand_rescale_exp (k : ℕ) (hk : k ≠ 0) (a : ℝ) :
    expand k hk (rescale a (exp ℝ)) = (exp ℝ).subst (C a * X ^ k) := by
  rw [rescale_eq_subst, expand_apply,
    subst_comp_subst_apply (HasSubst.smul_X' a) (HasSubst.X_pow hk),
    subst_smul (HasSubst.X_pow hk), subst_X (HasSubst.X_pow hk)]
  rw [smul_eq_C_mul]

/-- The two rank-two orbit types combine into the coefficient `1/6` in the exponent. -/
theorem profile_exponential_product :
    expand 2 (by decide) (rescale (1 / 8) (exp ℝ)) *
        expand 2 (by decide) (rescale (1 / 24) (exp ℝ)) *
        expand 1 (by decide) (rescale (1 / 2) (exp ℝ)) *
        expand 4 (by decide) (rescale (1 / 384) (exp ℝ)) =
      (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X ^ 2 +
        C (1 / 384 : ℝ) * X ^ 4) := by
  simp only [expand_rescale_exp, pow_one]
  simp (disch := simp) only [← exp_subst_add]
  congr 1
  rw [← add_mul, ← map_add, show (1 / 8 : ℝ) + 1 / 24 = 1 / 6 by norm_num]
  ring

end Erdos1162
