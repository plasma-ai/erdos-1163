module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith

/-!
# Prime budget for the distinct-order lower bound

In large degree there is a set `P` of primes with `∑ p ∈ P, p ≤ n` and
`(log 2 / 4 · log 2) √(n / log n) ≤ |P| log 2` (`eventually_prime_budget`). The primes are chosen
below the cutoff `√(n log n)`, using the lower bound `(log 2 / 2) y / log y ≤ π(y)` for large `y`.
This gives the coefficient `(log 2) ^ 2 / 4` in the logarithmic count.
-/

@[expose] public section

open Real Filter Topology

namespace Erdos1163

private theorem eventually_prime_count_lower :
    ∀ᶠ y : ℝ in atTop, (Real.log 2 / 2) * y / Real.log y ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have small := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).bound
    (show 0 < Real.log 2 / 8 by positivity)
  have shift : Tendsto (fun y : ℝ => y + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_id
  filter_upwards [eventually_ge_atTop (4 : ℝ), shift.eventually small] with y hy hs
  have hy2 : 0 ≤ y + 2 := by linarith
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hy2,
    abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ y + 2))] at hs
  have hy1 : 1 < y := by linarith
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.log_pos hy1).le) (Chebyshev.pi_ge' hy1)
  nlinarith [mul_nonneg hlog.le (show 0 ≤ y - 4 by linarith)]

private theorem tendsto_prime_cutoff :
    Tendsto (fun n : ℕ => sqrt ((n : ℝ) * log n)) atTop atTop := by
  exact tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private theorem tendsto_prime_scale :
    Tendsto (fun n : ℕ => sqrt ((n : ℝ) / log n)) atTop atTop := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (log_pos hx) (by linarith)
  have hi : Tendsto (fun x : ℝ => x / log x) atTop atTop := by
    simpa [Pi.inv_def, inv_div] using h.inv_tendsto_nhdsGT_zero
  exact tendsto_sqrt_atTop.comp (hi.comp tendsto_natCast_atTop_atTop)

private theorem eventually_prime_scales :
    ∀ᶠ n : ℕ in atTop, 1 < sqrt ((n : ℝ) * log n) ∧ sqrt ((n : ℝ) * log n) ≤ n ∧
      0 < log n ∧ sqrt ((n : ℝ) * log n) / log n = sqrt ((n : ℝ) / log n) ∧
      sqrt ((n : ℝ) / log n) * sqrt ((n : ℝ) * log n) = n := by
  filter_upwards [tendsto_prime_cutoff.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℕ)]
    with n hcut hn
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  have hlog' : sqrt (log n) ≠ 0 := (sqrt_pos.2 hlog).ne'
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨hcut, sqrt_le_iff.mpr ⟨hn', ?_⟩, hlog, ?_, ?_⟩
  · simpa [sq] using mul_le_mul_of_nonneg_left (log_le_self hn') hn'
  · rw [sqrt_mul hn', sqrt_div hn', mul_div_assoc, sqrt_div_self']
    ring
  · rw [sqrt_mul hn', sqrt_div hn']
    field_simp
    nlinarith [sq_sqrt hn']

private theorem choose_budgeted_primes (n : ℕ) (y b : ℝ)
    (hy : 0 ≤ y) (hb : 0 ≤ b) (hby : b * y = n)
    (hcount : (Real.log 2 / 2) * b ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ))
    (hlarge : 2 ≤ (Real.log 2 / 2) * b) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∑ p ∈ P, p) ≤ n ∧
      ((Real.log 2 / 4) * Real.log 2) * b ≤ P.card * Real.log 2 := by
  let k := ⌊(Real.log 2 / 2) * b⌋₊
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hk : k ≤ (Nat.primesLE ⌊y⌋₊).card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact Nat.floor_le_of_le hcount
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq hk
  refine ⟨P, fun p hp => (Nat.mem_primesLE.mp (hP hp)).2, ?_, ?_⟩
  · have hbound := Finset.sum_le_card_nsmul P id ⌊y⌋₊
      (fun p hp => (Nat.mem_primesLE.mp (hP hp)).1)
    have hk' : (k : ℝ) ≤ b := by
      refine (Nat.floor_le (mul_nonneg (by positivity) hb)).trans ?_
      calc
        _ ≤ 1 * b := mul_le_mul_of_nonneg_right (by linarith) hb
        _ = _ := one_mul _
    have hmul : (k : ℝ) * (⌊y⌋₊ : ℝ) ≤ n := by
      rw [← hby]
      exact mul_le_mul hk' (Nat.floor_le hy) (by positivity) hb
    have hbudget : k * ⌊y⌋₊ ≤ n := by exact_mod_cast hmul
    simp only [id_eq, nsmul_eq_mul, hcard] at hbound
    exact hbound.trans hbudget
  · rw [hcard]
    have hk' : (Real.log 2 / 4) * b ≤ (k : ℝ) := by
      have hfloor := Nat.sub_one_lt_floor ((Real.log 2 / 2) * b)
      dsimp [k]
      linarith
    calc
      _ = ((Real.log 2 / 4) * b) * Real.log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk' hlog.le

/-- Below the cutoff `√(n log n)`, enough distinct primes fit within the degree
budget to give the coefficient `(log 2)² / 4` in the logarithmic count. -/
theorem eventually_prime_budget :
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∑ p ∈ P, p) ≤ n ∧
      (log 2 / 4 * log 2) * sqrt ((n : ℝ) / log n) ≤ P.card * log 2 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have ha : 0 < log 2 / 2 := by positivity
  filter_upwards [eventually_prime_scales,
    tendsto_prime_cutoff.eventually eventually_prime_count_lower,
    tendsto_prime_scale.eventually_ge_atTop (2 / (log 2 / 2))] with n hscales hcount hsize
  obtain ⟨hy, hyn, _, hratio, hprod⟩ := hscales
  apply choose_budgeted_primes n (sqrt ((n : ℝ) * log n)) (sqrt ((n : ℝ) / log n))
    (sqrt_nonneg _) (sqrt_nonneg _) hprod
  · rw [← hratio, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_left (by positivity) (log_pos hy)
      (log_le_log (by linarith) hyn)).trans hcount
  · simpa only [mul_comm] using (div_le_iff₀ ha).mp hsize

end Erdos1163
