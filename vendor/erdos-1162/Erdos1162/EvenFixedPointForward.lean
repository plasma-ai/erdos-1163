module

public import Erdos1162.FixedPointDeletion
public import Erdos1162.RemainderCount
import Erdos1162.FixedWidthColdBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even forward bound for common fixed points

`HasCommonFixedPoint H` says that `H` fixes some label. In even degree `n ≥ 2`, deleting a marked
fixed point bounds the family ratio by `64 (n+1)³ 2^(-n/8)` times the unrestricted ratio in degree
`n - 1` (`common_fixed_point_even_predecessor`), so the family satisfies every polynomial forward
bound at even degree (`even_common_fixed_point_polynomial`).
-/

@[expose] public section

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

/-- A subgroup fixes at least one common label. -/
def HasCommonFixedPoint {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ x, ∀ g ∈ H, g x = x

private theorem marked_fixed_point_benchmark_ratio_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    (n : ℝ) * subgroupCountBenchmark (n - 1) / subgroupCountBenchmark n ≤
      64 * ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) := by
  let b := n - 1
  have hbn : b + 1 = n := by dsimp [b]; omega
  have hk : b / 2 + 1 ≤ (b + 1) / 2 := by
    obtain ⟨r, hr⟩ := he
    dsimp [b]
    omega
  have hpoint : (n : ℝ) * subgroupCountBenchmark b / subgroupCountBenchmark n ≤
      (4 * (2 : ℝ) ^ (((1 : ℝ) + 1) / 4)) * (2 * ((n : ℝ) + 1)) ^ 3 *
        (2 : ℝ) ^ (-((1 : ℝ) / 4) * b) := by
    have h := benchmark_pointing_le_of_half_difference b 1 1 hk
    rw [Nat.descFactorial_one, hbn] at h
    simpa only [Nat.reduceAdd, Nat.cast_one] using h
  have hconst : (2 : ℝ) ^ (((1 : ℝ) + 1) / 4) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hexp : (2 : ℝ) ^ (-((1 : ℝ) / 4) * b) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hb : n ≤ 2 * b := by dsimp [b]; omega
    linarith only [show (n : ℝ) ≤ 2 * (b : ℝ) by exact_mod_cast hb]
  calc
    _ ≤ _ := hpoint
    _ ≤ (4 * 2) * (2 * ((n : ℝ) + 1)) ^ 3 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hconst (by norm_num)) (by positivity))
        hexp (by positivity) (by positivity)
    _ = _ := by rw [Nat.cast_add, Nat.cast_one]; ring

/-- In even degree, deleting a marked fixed point has an exponentially small
coefficient on the unrestricted predecessor count. -/
theorem common_fixed_point_even_predecessor {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    subgroupFamilyRatio n HasCommonFixedPoint ≤
      64 * ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) *
        subgroupFamilyRatio (n - 1) (fun _ => True) := by
  let b := n - 1
  have hbn : b + 1 = n := by dsimp [b]; omega
  have hmark := card_subgroups_with_fixed_point_le b
  rw [hbn] at hmark
  have hc : (Nat.card {H : Subgroup (Perm (Fin n)) // HasCommonFixedPoint H} : ℝ) ≤
      (n : ℝ) * Nat.card (Subgroup (Perm (Fin b))) := by
    unfold HasCommonFixedPoint
    exact_mod_cast hmark
  have htotal : subgroupFamilyRatio b (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin b))) : ℝ) / subgroupCountBenchmark b := by
    simp [subgroupFamilyRatio]
  calc
    _ ≤ ((n : ℝ) * Nat.card (Subgroup (Perm (Fin b)))) / subgroupCountBenchmark n := by
      rw [subgroupFamilyRatio]
      exact div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le
    _ = ((n : ℝ) * subgroupCountBenchmark b / subgroupCountBenchmark n) *
          subgroupFamilyRatio b (fun _ => True) := by
      rw [htotal]
      field_simp [(subgroupCountBenchmark_pos b).ne', (subgroupCountBenchmark_pos n).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (marked_fixed_point_benchmark_ratio_even hn he)
      (familyRatio_nonneg b _)

/-- The fixed-point family contributes a polynomially small forward row of
any prescribed degree in even ambient degree. -/
theorem even_common_fixed_point_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n HasCommonFixedPoint ≤
        K / ((n + 1 : ℕ) : ℝ) ^ k *
          (1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True)) := by
  refine ⟨64 * (2 : ℝ) ^ (k + 3), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    eventually_shifted_pow_le_mul_two_rpow 1 (k + 3) (c := 1 / 8) (by norm_num)]
    with n hn hpoly he
  replace hpoly : ((n + 1 : ℕ) : ℝ) ^ (k + 3) * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) ≤
      ((1 + 1 : ℕ) : ℝ) ^ (k + 3) * (2 : ℝ) ^ (-((1 / 8 : ℝ) / 2) * n) := by
    have h := mul_le_mul_of_nonneg_right hpoly
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ) * n))
    rwa [mul_assoc, ← Real.rpow_add (by norm_num),
      show (1 / 8 : ℝ) * n / 2 + -(1 / 8) * n = -((1 / 8) / 2) * n by ring] at h
  let t : ℝ := ((n + 1 : ℕ) : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : (2 : ℝ) ^ (-((1 / 8 : ℝ) / 2) * n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : t ^ (k + 3) * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) ≤ (2 : ℝ) ^ (k + 3) := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity) hsmall)
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using hpoly
  have hcoeff : 64 * t ^ 3 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) ≤
      (64 * (2 : ℝ) ^ (k + 3)) / t ^ k := by
    apply (le_div_iff₀ (pow_pos ht k)).mpr
    calc
      _ = 64 * (t ^ (k + 3) * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  have hsum : subgroupFamilyRatio (n - 1) (fun _ => True) ≤
      1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True) := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega))
  exact (common_fixed_point_even_predecessor hn he).trans
    (mul_le_mul hcoeff hsum (familyRatio_nonneg _ _) (by positivity))

end Erdos1162
