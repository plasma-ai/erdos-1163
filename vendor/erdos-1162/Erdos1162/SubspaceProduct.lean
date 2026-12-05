module

public import Erdos1162.SubspaceCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian binomial bounds for binary subspaces

`binaryGaussianBinomial R k` is the Gaussian binomial coefficient over `𝔽₂`; it equals
`binaryRankCount R k` for `k ≤ R`, and the coefficients sum to the number of subspaces of `𝔽₂^R`.
The rank counts satisfy `binaryRankCount R k ≤ 4 · 2^((R-k)k)`, and
`2^((R-k)k) ≤ binaryRankCount R k` for `k ≤ R`, so `𝔽₂^R` has at most `4 (R+1) 2^⌊R²/4⌋` subspaces
(`card_binarySubspace_le_four_mul_pow`, with a real form `card_binarySubspace_le_quadratic`).
-/

public section

namespace Erdos1162

/-- The Gaussian binomial coefficient over the field with two elements. -/
def binaryGaussianBinomial (R k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, ((2 : ℚ)^R - 2^i) / ((2 : ℚ)^k - 2^i)

theorem binaryRankCount_eq_gaussian (R k : ℕ) (hk : k ≤ R) :
    (binaryRankCount R k : ℚ) = binaryGaussianBinomial R k := by
  have hpow {i j : ℕ} (hij : i ≤ j) : (2 : ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) hij
  have h := congrArg (fun x : ℕ => (x : ℚ)) (binaryRankCount_frames R k hk)
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_sub (hpow (Fin.isLt _).le),
    Nat.cast_sub (hpow ((Fin.isLt _).le.trans hk)), Nat.cast_pow, Nat.cast_ofNat] at h
  rw [binaryGaussianBinomial, ← Fin.prod_univ_eq_prod_range, Finset.prod_div_distrib]
  apply (eq_div_iff ?_).2 h
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hi : (2 : ℚ)^i.val < 2^k := pow_lt_pow_right₀ (by norm_num) i.isLt
  exact sub_ne_zero.mpr (ne_of_gt hi)

/-- The number of binary subspaces of a given dimension is at least the leading
power of two in the Gaussian binomial coefficient. -/
theorem pow_le_binaryRankCount (R k : ℕ) (hk : k ≤ R) :
    2 ^ ((R - k) * k) ≤ binaryRankCount R k := by
  suffices h : (2 : ℚ) ^ ((R - k) * k) ≤ (binaryRankCount R k : ℚ) by exact_mod_cast h
  rw [binaryRankCount_eq_gaussian _ _ hk, binaryGaussianBinomial, pow_mul]
  calc
    _ = ∏ _i ∈ Finset.range k, (2 : ℚ) ^ (R - k) := by simp
    _ ≤ _ := by
      gcongr with i hi
      have hdiv : (0 : ℚ) < 2 ^ k - 2 ^ i := sub_pos.mpr
        (pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.mp hi))
      apply (le_div_iff₀ hdiv).mpr
      have hR : (2 : ℚ) ^ R = 2 ^ (R-k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hR, mul_sub]
      have hc : (1 : ℚ) ≤ 2 ^ (R-k) := one_le_pow₀ (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2 : ℚ)^i)]

/-- The sum of the Gaussian binomial coefficients counts all binary subspaces. -/
theorem binarySubspaceCount_eq_gaussian_sum (R : ℕ) :
    (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℚ) =
      ∑ k ∈ Finset.range (R+1), binaryGaussianBinomial R k := by
  classical
  have h := card_binarySubspace_rank_event R (fun _ => True)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))] at h
  simp only [Finset.filter_true] at h
  rw [h, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k hk =>
    binaryRankCount_eq_gaussian R k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private theorem half_pow_succ_le_half (n : ℕ) : (1/2 : ℚ)^(n+1) ≤ 1/2 := by
  rw [pow_succ]
  exact mul_le_of_le_one_left (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))

private theorem binary_density_tail_le (n : ℕ) :
    (1/2 : ℚ) + (1/2)^(n+1) ≤ ∏ i ∈ Finset.range n, (1 - (1/2 : ℚ)^(i+2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.prod_range_succ]
      let t := (1/2 : ℚ)^(n+1)
      have ht₀ : 0 ≤ t := by dsimp [t]; positivity
      have ht₁ : t ≤ 1/2 := half_pow_succ_le_half n
      have he : (1/2 : ℚ)^(n+2) = t/2 := by
        rw [pow_succ]
        change t*(1/2) = t/2
        ring
      change (1/2 : ℚ) + (1/2)^(n+2) ≤
        (∏ i ∈ Finset.range n, (1 - (1/2 : ℚ)^(i+2))) * (1-(1/2)^(n+2))
      rw [he]
      have hfactor : 0 ≤ (1 : ℚ) - t/2 := by linarith
      calc
        _ ≤ (1/2 + t) * (1 - t/2) := by
          nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hfactor

private theorem binary_density_product_le (k : ℕ) :
    (1/4 : ℚ) ≤ ∏ i ∈ Finset.range k, (1 - (1/2 : ℚ)^(i+1)) := by
  cases k with
  | zero => norm_num
  | succ k =>
      rw [Finset.prod_range_succ']
      norm_num only [zero_add, pow_one]
      have htail : (1/2 : ℚ) ≤ ∏ i ∈ Finset.range k, (1 - (1/2 : ℚ)^(i+2)) :=
        (le_add_of_nonneg_right (by positivity)).trans (binary_density_tail_le k)
      calc
        (1/4 : ℚ) = (1/2)*(1/2) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right htail (by norm_num : (0 : ℚ) ≤ 1/2)

private theorem normalized_binary_denominator_lower (k : ℕ) :
    (1/4 : ℚ) ≤ ∏ i ∈ Finset.range k, (1 - (2 : ℚ)^i / 2^k) := by
  have he :
      (∏ i ∈ Finset.range k, (1 - (2 : ℚ)^i / 2^k)) =
        ∏ i ∈ Finset.range k, (1 - (1/2 : ℚ)^(i+1)) := by
    calc
      _ = ∏ i ∈ Finset.range k, (1 - (2 : ℚ)^(k-1-i) / 2^k) :=
        (Finset.prod_range_reflect (fun i => 1 - (2 : ℚ)^i / 2^k) k).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hp : (2 : ℚ)^k = 2^(k-1-i) * 2^(i+1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hp, div_mul_eq_div_div, div_self (by positivity : (2 : ℚ)^(k-1-i) ≠ 0), one_div_pow]
  rw [he]
  exact binary_density_product_le k

/-- A binary rank fiber is at most four times the leading power of two
in its Gaussian coefficient. Dimensions above the ambient dimension
have empty rank fibers. -/
theorem binaryRankCount_le_four_mul_pow (R k : ℕ) :
    binaryRankCount R k ≤ 4 * 2^((R-k)*k) := by
  by_cases hk : k ≤ R
  · suffices h : (binaryRankCount R k : ℚ) ≤ 4 * 2^((R-k)*k) by exact_mod_cast h
    rw [binaryRankCount_eq_gaussian _ _ hk, binaryGaussianBinomial]
    let d := ∏ i ∈ Finset.range k, (1 - (2 : ℚ)^i / 2^k)
    have hd : (1/4 : ℚ) ≤ d := normalized_binary_denominator_lower k
    calc
      _ ≤ ∏ i ∈ Finset.range k, ((2 : ℚ)^R / (2^k - 2^i)) := by
        have hnonneg (i : ℕ) (hi : i ∈ Finset.range k) :
            0 ≤ ((2 : ℚ)^R - 2^i) / (2^k - 2^i) := by
          have hik := (Finset.mem_range.mp hi).le
          exact div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (hik.trans hk)))
            (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) hik))
        have hle (i : ℕ) (hi : i ∈ Finset.range k) :
            ((2 : ℚ)^R - 2^i) / (2^k - 2^i) ≤ 2^R / (2^k - 2^i) := by
          have hd₀ : (0 : ℚ) ≤ 2^k - 2^i :=
            sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
          exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hd₀
        gcongr 1 with i hi
        · exact hnonneg
        · exact hle i hi
      _ = ∏ i ∈ Finset.range k, ((2 : ℚ)^(R-k) / (1 - 2^i / 2^k)) := by
        apply Finset.prod_congr rfl
        intro i _
        have hR : (2 : ℚ)^R = (2 : ℚ)^(R-k) * 2^k := by rw [← pow_add, Nat.sub_add_cancel hk]
        have he : (2 : ℚ)^k - 2^i = 2^k * (1 - 2^i / 2^k) := by
          rw [mul_sub, mul_one, mul_div_cancel₀]
          positivity
        rw [hR, he, mul_comm ((2 : ℚ)^k) (1-2^i/2^k)]
        exact mul_div_mul_right _ _ (by positivity)
      _ = (2 : ℚ)^((R-k)*k) / d := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, pow_mul]
      _ ≤ (2 : ℚ)^((R-k)*k) / (1/4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
      _ = _ := by ring
  · let : IsEmpty {S : Submodule (ZMod 2) (Fin R → ZMod 2) //
        Module.finrank (ZMod 2) S = k} :=
      ⟨fun S => hk (by simpa [S.property] using S.val.finrank_le)⟩
    simp [binaryRankCount]

private theorem binary_rank_exponent_le (R k : ℕ) (hk : k ≤ R) :
    (R-k)*k ≤ R^2/4 := by
  have hsum : (R : ℤ) = ((R-k : ℕ) : ℤ) + k := by
    exact_mod_cast (Nat.sub_add_cancel hk).symm
  have h : (4 : ℤ) * ((R-k : ℕ) : ℤ) * (k : ℤ) ≤ (R : ℤ)^2 := by
    rw [hsum]
    nlinarith only [sq_nonneg (((R-k : ℕ) : ℤ) - (k : ℤ))]
  have hz : ((4*((R-k)*k) : ℕ) : ℤ) ≤ ((R^2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h
  have hnat : 4*((R-k)*k) ≤ R^2 := by exact_mod_cast hz
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  simpa only [Nat.mul_comm _ 4] using hnat

/-- Summing the rank fibers bounds the total number of binary subspaces
by four times the number of possible ranks times the maximal leading power. -/
theorem card_binarySubspace_le_four_mul_pow (R : ℕ) :
    Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) ≤ 4*(R+1)*2^(R^2/4) := by
  classical
  have he := card_binarySubspace_rank_event R (fun _ => True)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))] at he
  simp only [Finset.filter_true] at he
  rw [he]
  calc
    _ ≤ ∑ k ∈ Finset.range (R+1), (4*2^(R^2/4) : ℕ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply (binaryRankCount_le_four_mul_pow R k).trans
      have hk' : k ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (binary_rank_exponent_le R k hk'))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      ring

/-- The real-valued quadratic bound for the total number of binary subspaces. -/
theorem card_binarySubspace_le_quadratic (R : ℕ) :
    (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) ≤
      4 * ((R : ℝ) + 1) * (2 : ℝ)^((R : ℝ)^2/4) := by
  have he : ((R^2/4 : ℕ) : ℝ) ≤ (R : ℝ)^2/4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact_mod_cast Nat.div_mul_le_self (R^2) 4
  calc
    _ ≤ 4 * ((R : ℝ)+1) * (2 : ℝ)^(R^2/4 : ℕ) := by
      exact_mod_cast card_binarySubspace_le_four_mul_pow R
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

end Erdos1162
