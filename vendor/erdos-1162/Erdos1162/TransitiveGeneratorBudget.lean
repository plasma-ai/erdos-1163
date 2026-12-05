module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transitive generator ceiling

`transitiveGeneratorCeiling n = ⌈n / √(log₂ n)⌉` is the rounded generator bound, a coarse form of
Tracey's bound. It is eventually at most `ε n` for every `ε > 0`
(`transitiveGeneratorCeiling_eventually_le`), and the cost `n! 2^(n · transitiveGeneratorCeiling n)`
of choosing a Sylow subgroup and a generator tuple inside it is eventually at most `2^(ε n²)`
(`transitiveSylowBudget_eventually`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- The rounded generator bound for a transitive permutation group of degree `n`, a coarse
form of Tracey's bound. -/
noncomputable def transitiveGeneratorCeiling (n : ℕ) : ℕ :=
  ⌈(n : ℝ) / Real.sqrt (Real.logb 2 n)⌉₊

/-- The ceiling in the generator bound grows sublinearly in the degree. -/
theorem transitiveGeneratorCeiling_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (transitiveGeneratorCeiling n : ℝ) ≤ ε * n := by
  have hs := Real.tendsto_sqrt_atTop.comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hs.eventually_ge_atTop (1 / (ε / 2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (ε / 2))] with n hn hsizen
  change 1 / (ε / 2) ≤ Real.sqrt (Real.logb 2 n) at hn
  have hden : 0 < Real.sqrt (Real.logb 2 n) := (by positivity : 0 < 1 / (ε / 2)).trans_le hn
  have htwo := (div_le_iff₀ hhalf).mp hn
  have hsize := (div_le_iff₀ hhalf).mp hsizen
  have hquot : (n : ℝ) / Real.sqrt (Real.logb 2 n) ≤ (ε / 2) * n := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact le_trans (Nat.ceil_lt_add_one (by positivity)).le (by linarith)

/-- Choosing a Sylow subgroup and a generator tuple inside it costs a subquadratic
exponent, even after allowing all relabellings. -/
theorem transitiveSylowBudget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n.factorial * 2 ^ (n * transitiveGeneratorCeiling n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (ε * (n : ℝ)^2) := by
  have hsmall := tendsto_natCast_atTop_atTop (R := ℝ) <|
    (Real.isLittleO_logb_id_atTop (b := 2)).bound (half_pos hε)
  filter_upwards [hsmall, transitiveGeneratorCeiling_eventually_le (ε/2) (half_pos hε),
    eventually_ge_atTop (1 : ℕ)] with n hlog hd hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog' : Real.logb 2 n ≤ (ε / 2) * n := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg hn'.le] using hlog
  have hfact : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
  push_cast
  calc
    _ ≤ ((n : ℝ) ^ n) * 2 ^ (n * transitiveGeneratorCeiling n) :=
      mul_le_mul_of_nonneg_right hfact (by positivity)
    _ = (2 : ℝ) ^ (Real.logb 2 n * n + n * (transitiveGeneratorCeiling n : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn', Real.rpow_natCast]
      rw [← Nat.cast_mul, Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith only [mul_le_mul_of_nonneg_right hlog' hn'.le,
        mul_le_mul_of_nonneg_right hd hn'.le]

end Erdos1162
