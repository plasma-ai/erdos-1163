module

public import Erdos1163.ShellSubgroupOrders
import Erdos1163.ModerateShellEntropy
import Erdos1163.OrderShellScales
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct-order upper bound from shell decompositions

Fix positive integers `R` and `B`. If in every degree `n` each attainable order has a decomposition
on each shell `j` with budget `B*n` when `R²*n < (2^j)²` and `B*(Nat.log 2 n + 1)²*n` otherwise,
then `logCount n ≤ C * √(n / log n)` for some `C > 0` and all sufficiently large `n`
(`distinct_order_count_upper_of_shell_decomposition_at`). Assuming `LargePrimeFixedPointBoundAt F R`
with `2 ≤ F ≤ R²` gives the same conclusion (`distinct_order_count_upper_of_fixed_points_at`),
including the case `F = R = 4`.
-/

@[expose] public section

open Filter

namespace Erdos1163

/-- Shell-local decompositions with a squared logarithmic loss below
`R * sqrt n` and a common linear budget above it give the matching
logarithmic upper bound for distinct subgroup orders. -/
theorem distinct_order_count_upper_of_shell_decomposition_at (R B : ℕ) (hR : 1 ≤ R) (hB : 0 < B)
    (hdecomp : ∀ n j m : ℕ, m ∈ attainableOrders n →
      ShellOrderDecomposition (primeShell n j) (shellOrderCoefficientAt R B n j * n) m) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ C * Real.sqrt ((n : ℝ) / Real.log n) := by
  classical
  obtain ⟨A, D, hA, hD, hscales⟩ := eventually_order_shell_scales
  let c : ℝ := 1 / Real.log 2 + 1
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₀ : 0 < (R : ℝ) := zero_lt_one.trans_le hR'
  obtain ⟨Cmid, hCmid, hsum_mid⟩ := sum_log_choose_le_of_moderate_shells_at
    (A := 2 * A) (B := (B : ℝ) * c ^ 2) (U := 2 * (R : ℝ))
    (by positivity) (by positivity) (by positivity)
  obtain ⟨Chigh, hChigh, hsum_high⟩ := sum_log_choose_le_of_dyadic_bounds hA
    (show 0 < 2 * (B : ℝ) by positivity)
  refine ⟨D + 2 * (Cmid + Chigh), by positivity, eventually_atTop.1 ?_⟩
  have hlog_tendsto : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hscales, eventually_ge_atTop (1 : ℕ), hlog_tendsto.eventually_ge_atTop 1]
    with n hn hn₁ hlog₁
  obtain ⟨L, J, hL, hb, hsmall, hn, hpi⟩ := hn
  have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁'
  have hlog : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog₁
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn₁'
  have hcutoff : Real.sqrt (n : ℝ) ≤ (R : ℝ) * Real.sqrt n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR' (Real.sqrt_nonneg (n : ℝ))
  obtain ⟨Jfloor, hJfloor_lo, hJfloor_hi⟩ := exists_dyadic_cutoff (hsqrt.trans hcutoff)
  let Jmid := Jfloor + 1
  let b := Real.sqrt ((n : ℝ) / Real.log n)
  let s := orderShellIndices n L
  let sMid := s.filter (· ≤ Jmid)
  let sHigh := s.filter (fun j => ¬ j ≤ Jmid)
  let budget (j : ℕ) := shellOrderCoefficientAt R B n j * n
  let M (j : ℕ) := (primeShell n j).card
  let K (j : ℕ) := budget j / 2 ^ j
  have hM (j : ℕ) (hj : j ∈ s) :
      (M j : ℝ) ≤ A * b * (2 : ℝ) ^ j / (2 : ℝ) ^ J := by
    have hcard : M j ≤ Nat.primeCounting (2 ^ (j + 1)) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hp, _, hle⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hle, (Nat.mem_primesLE.mp hp).2⟩
    exact (show (M j : ℝ) ≤ Nat.primeCounting (2 ^ (j + 1)) by
      exact_mod_cast hcard).trans (hpi j (Finset.mem_filter.mp hj).2)
  have hratio : b / (2 : ℝ) ^ J ≤ 2 / Real.log n := by
    apply (div_le_div_iff₀ (by positivity) hlog).mpr
    have hb_sq : b ^ 2 = (n : ℝ) / Real.log n := Real.sq_sqrt (by positivity)
    apply (mul_le_mul_iff_right₀ hb).mp
    calc
      b * (b * Real.log n) = b ^ 2 * Real.log n := by ring
      _ = n := by rw [hb_sq]; field_simp
      _ ≤ 2 * b * (2 : ℝ) ^ J := hn
      _ = _ := by ring
  have hM_mid (j : ℕ) (hj : j ∈ sMid) : (M j : ℝ) ≤ (2 * A) * (2 : ℝ) ^ j / Real.log n := by
    calc
      _ ≤ A * b * (2 : ℝ) ^ j / (2 : ℝ) ^ J := hM j (Finset.mem_filter.mp hj).1
      _ = (A * (2 : ℝ) ^ j) * (b / (2 : ℝ) ^ J) := by ring
      _ ≤ (A * (2 : ℝ) ^ j) * (2 / Real.log n) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  have hKdiv (j : ℕ) : (K j : ℝ) * (2 : ℝ) ^ j ≤ (budget j : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (budget j) (2 ^ j)
  have hlog_nat : (Nat.log 2 n : ℝ) + 1 ≤ c * Real.log n := by
    have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at h
    calc
      _ ≤ Real.log n / Real.log 2 + Real.log n := add_le_add ((le_div_iff₀ hlog₂).mpr h) hlog₁
      _ = _ := by dsimp only [c]; ring
  have hK_mid (j : ℕ) (_ : j ∈ sMid) :
      (K j : ℝ) ≤ ((B : ℝ) * c ^ 2) * n * Real.log n ^ 2 / (2 : ℝ) ^ j := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hcoef : shellOrderCoefficientAt R B n j ≤ B * (Nat.log 2 n + 1) ^ 2 := by
      unfold shellOrderCoefficientAt
      split
      · exact Nat.le_mul_of_pos_right _ (by positivity)
      · exact le_rfl
    calc
      _ ≤ (budget j : ℝ) := hKdiv j
      _ ≤ (B : ℝ) * ((Nat.log 2 n : ℝ) + 1) ^ 2 * n := by
        exact_mod_cast Nat.mul_le_mul_right n hcoef
      _ ≤ (B : ℝ) * (c * Real.log n) ^ 2 * n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog_nat 2) hB'.le) hn₀.le
      _ = _ := by ring
  have hK_high (j : ℕ) (hj : j ∈ sHigh) :
      (K j : ℝ) ≤ (2 * (B : ℝ)) * b * (2 : ℝ) ^ J / (2 : ℝ) ^ j := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hjmid : Jmid ≤ j := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)
    have hp : (R : ℝ) * Real.sqrt (n : ℝ) < (2 : ℝ) ^ j :=
      hJfloor_hi.trans_le (pow_le_pow_right₀ (by norm_num) hjmid)
    have hlarge : R ^ 2 * n < ((2 : ℕ) ^ j) ^ 2 := by
      have hreal : (R : ℝ) ^ 2 * n < ((2 : ℝ) ^ j) ^ 2 := by
        calc
          _ = ((R : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn₀.le]
          _ < _ := pow_lt_pow_left₀ hp (by positivity) (by decide)
      exact_mod_cast hreal
    calc
      _ ≤ (budget j : ℝ) := hKdiv j
      _ = (B : ℝ) * n := by simp [budget, shellOrderCoefficientAt, hlarge]
      _ ≤ (B : ℝ) * (2 * b * (2 : ℝ) ^ J) := mul_le_mul_of_nonneg_left hn hB'.le
      _ = _ := by ring
  have hJmid_lo : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ Jmid := hcutoff.trans hJfloor_hi.le
  have hJmid_hi : (2 : ℝ) ^ Jmid ≤ (2 * (R : ℝ)) * Real.sqrt (n : ℝ) := by
    dsimp only [Jmid]
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hJfloor_lo (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  let q (j : ℕ) : ℝ := (M j + K j).choose (K j)
  have hsum : (∑ j ∈ s, Real.log (q j)) ≤ (Cmid + Chigh) * b := by
    calc
      _ = (∑ j ∈ sMid, Real.log (q j)) + ∑ j ∈ sHigh, Real.log (q j) :=
        (Finset.sum_filter_add_sum_filter_not s (· ≤ Jmid) (fun j => Real.log (q j))).symm
      _ ≤ Cmid * b + Chigh * b := add_le_add
        (hsum_mid sMid Jmid M K hn₀ hlog₁ hJmid_lo hJmid_hi
          (fun _ hj => (Finset.mem_filter.mp hj).2) hM_mid hK_mid)
        (hsum_high sHigh J M K hb (fun j hj => hM j (Finset.mem_filter.mp hj).1) hK_high)
      _ = _ := by ring
  have hq (j : ℕ) : 0 < q j := by
    dsimp only [q]
    exact_mod_cast Nat.choose_pos (Nat.le_add_left (K j) (M j))
  have hq' : ∀ j ∈ s, q j ^ 2 ≠ 0 := fun j _ => pow_ne_zero _ (hq j).ne'
  have hcard : ((attainableOrders n).ncard : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (2 ^ L + 1) * ∏ j ∈ s, q j ^ 2 := by
    dsimp only [q, M, K, s]
    exact_mod_cast card_attainableOrders_le_orderShells_of_shell_decomposition n L budget hL
      (fun j _ m hm => hdecomp n j m hm)
  have hone : 1 ∈ attainableOrders n := by
    refine ⟨⊥, ?_⟩
    simp
  have hpos : 0 < ((attainableOrders n).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range _)).2 ⟨1, hone⟩
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    logCount n ≤ Real.log (((n + 1 : ℕ) : ℝ) ^ (2 ^ L + 1) * ∏ j ∈ s, q j ^ 2) :=
      Real.log_le_log hpos hcard
    _ = ((2 ^ L + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) +
        2 * ∑ j ∈ s, Real.log (q j) := by
      rw [Real.log_mul (pow_ne_zero _ hn') (Finset.prod_ne_zero_iff.mpr hq'),
        Real.log_pow, Real.log_prod hq', Finset.mul_sum]
      simp_rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ D * b + 2 * ((Cmid + Chigh) * b) :=
      add_le_add hsmall (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = (D + 2 * (Cmid + Chigh)) * b := by ring

/-- The shell decomposition with cutoff `4 * sqrt n` gives the matching
upper bound on the logarithmic count of distinct subgroup orders. -/
theorem distinct_order_count_upper_of_shell_decomposition (B : ℕ) (hB : 0 < B)
    (hdecomp : ∀ n j m : ℕ, m ∈ attainableOrders n →
      ShellOrderDecomposition (primeShell n j) (shellOrderCoefficient B n j * n) m) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ C * Real.sqrt ((n : ℝ) / Real.log n) :=
  distinct_order_count_upper_of_shell_decomposition_at 4 B (by decide) hB hdecomp

/-- A restricted large-prime fixed-point estimate with any fixed cutoff
and permitted fixed-point constant gives the sharp logarithmic upper bound. -/
theorem distinct_order_count_upper_of_fixed_points_at {F R : ℕ} (hF : 2 ≤ F) (hFR : F ≤ R ^ 2)
    (hfixed : LargePrimeFixedPointBoundAt.{0} F R) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ C * Real.sqrt ((n : ℝ) / Real.log n) := by
  have hR : 1 ≤ R := by
    by_contra! hnR
    have hz : R = 0 := by omega
    subst R
    simp at hFR
    omega
  obtain ⟨B, hB, hdecomp⟩ := exists_shell_order_decomposition_of_fixed_points_at hF hFR hfixed
  exact distinct_order_count_upper_of_shell_decomposition_at R B hR hB hdecomp

/-- The restricted large-prime fixed-point estimate gives the sharp
logarithmic upper bound for distinct subgroup orders. -/
theorem distinct_order_count_upper_of_fixed_points (hfixed : RestrictedLargePrimeFixedPointBound.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ C * Real.sqrt ((n : ℝ) / Real.log n) :=
  distinct_order_count_upper_of_fixed_points_at (F := 4) (R := 4) (by decide) (by decide) hfixed

end Erdos1163
