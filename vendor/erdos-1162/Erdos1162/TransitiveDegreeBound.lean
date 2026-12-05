module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prime factors of the degree and the generator ceiling

A product of numbers that are each at least two is at least `2` to the number of factors, so a
positive `w` has at most `⌊log₂ w⌋` prime factors counted with multiplicity
(`primeFactors_length_le_log`). For `w ≥ 2` this count is less than `⌈w / √(log₂ w)⌉`
(`primeFactors_length_lt_tracey_ceiling`), and any fixed multiple of `log₂ n` is eventually at most
`n / √(log₂ n)` (`eventually_logb_mul_le_tracey`).
-/

public section

namespace Erdos1162

/-- A product of natural numbers, each at least two, is at least two to the power of
their number. -/
theorem two_pow_length_le_prod_of_two_le (l : List ℕ) (hl : ∀ a ∈ l, 2 ≤ a) :
    2 ^ l.length ≤ l.prod :=
  List.pow_length_le_prod l 2 hl

/-- Each prime factor contributes at least two to the product. -/
theorem primeFactors_length_le_log {w : ℕ} (hw : w ≠ 0) :
    w.primeFactorsList.length ≤ Nat.log 2 w := by
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hw).2
  have h := two_pow_length_le_prod_of_two_le w.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rwa [Nat.prod_primeFactorsList hw] at h

private theorem sq_mul_succ_le_four_pow (m : ℕ) : m ^ 2 * (m + 1) ≤ 4 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases m with _ | _ | k
    · decide
    · decide
    · rw [pow_succ]
      have hstep : (k + 3) ^ 2 * (k + 4) ≤ (k + 2) ^ 2 * (k + 3) * 4 := by
        nlinarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3)]
      exact hstep.trans (Nat.mul_le_mul_right 4 ih)

/-- The degree's number of prime factors, counted with multiplicity, leaves room
for one additional generator in the transitive permutation bound. -/
theorem primeFactors_length_lt_tracey_ceiling {w : ℕ} (hw : 2 ≤ w) :
    w.primeFactorsList.length < ⌈(w : ℝ) / Real.sqrt (Real.logb 2 w)⌉₊ := by
  let m := Nat.log 2 w
  have hw₀ : w ≠ 0 := by omega
  have hl : w.primeFactorsList.length ≤ m := primeFactors_length_le_log hw₀
  have hm : 0 < m := by
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hw₀).2 (by simpa using hw)
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog : 0 < Real.logb 2 w := Real.logb_pos (by norm_num) (by exact_mod_cast hw)
  have hnext : Real.logb 2 w < (m : ℝ) + 1 := by
    dsimp only [m]
    rw [← Real.natFloor_logb_natCast 2 w]
    exact Nat.lt_floor_add_one _
  have hpow : m ^ 2 * (m + 1) ≤ w ^ 2 := by
    calc
      _ ≤ 4 ^ m := sq_mul_succ_le_four_pow _
      _ = (2 ^ m) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ w ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hw₀) _
  have hpow' : (m : ℝ) ^ 2 * (m + 1) ≤ (w : ℝ) ^ 2 := by exact_mod_cast hpow
  apply lt_of_le_of_lt hl (Nat.lt_ceil.mpr ?_)
  apply (lt_div_iff₀ (Real.sqrt_pos.2 hlog)).2
  have hsq : ((m : ℝ) * Real.sqrt (Real.logb 2 w))^2 < (w : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt hlog.le]
    exact (mul_lt_mul_of_pos_left hnext (sq_pos_of_pos hmreal)).trans_le hpow'
  nlinarith only [hsq, show 0 ≤ (w : ℝ) by positivity,
    show 0 ≤ (m : ℝ) * Real.sqrt (Real.logb 2 w) by positivity]

open Filter in
/-- Any fixed multiple of the logarithm eventually lies below the generator bound. -/
theorem eventually_logb_mul_le_tracey (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ) * Real.logb 2 n ≤ (n : ℝ) / Real.sqrt (Real.logb 2 n) := by
  have h := ((Real.isLittleO_pow_logb_id_atTop (b := 2) (n := 2)).const_mul_left (k : ℝ)
    |>.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).eventuallyLE
  filter_upwards [h, eventually_ge_atTop 2] with n hkn hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn'
  have hkn' : (k : ℝ) * Real.logb 2 n ^ 2 ≤ n := by
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (k : ℝ) * Real.logb 2 n ^ 2), abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)] using hkn
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by linarith))).2
  calc
    _ ≤ (k : ℝ) * Real.logb 2 n * Real.logb 2 n :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hlog (by decide)⟩)
        (mul_nonneg (Nat.cast_nonneg k) (by linarith))
    _ = _ := by rw [mul_assoc, ← sq]
    _ ≤ _ := hkn'

end Erdos1162
