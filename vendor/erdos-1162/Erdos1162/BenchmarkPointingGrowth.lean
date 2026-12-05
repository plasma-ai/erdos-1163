module

public import Erdos1162.LowRankUpperBound
public import Erdos1162.ProfileWeightGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Growth of the benchmark and the cost of marking a support

For every `δ > 0`, `subgroupCountBenchmark_eventually_ge_quadratic` gives the eventual lower bound
`2^((1/16-δ)n²)` for the benchmark. Writing `B(n) = subgroupCountBenchmark n`,
`benchmark_pointing_le_of_half_difference` bounds `(b+w)! B(b)/(b! B(b+w))` by a factor polynomial
in `b` for fixed `w,k`, times `2^(-kb/4)`, whenever `⌊b/2⌋ + k ≤ ⌊(b+w)/2⌋`. `benchmark_pointing_le`
specializes this to `k = ⌊w/2⌋`.
-/

public section

open Filter
open scoped BigOperators Topology

namespace Erdos1162

/-- The leading term eventually exceeds every quadratic exponential with
base-two exponent coefficient less than one sixteenth. -/
theorem subgroupCountBenchmark_eventually_ge_quadratic {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^((1/16-δ)*(n:ℝ)^2) ≤ subgroupCountBenchmark n := by
  obtain ⟨N,hN⟩ := exists_nat_ge (1/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  let k := n/4
  have hk₁ : (4:ℝ)*k ≤ n := by
    exact_mod_cast (show 4*k ≤ n by dsimp [k]; omega)
  have hk₂ : (n:ℝ) ≤ 4*k+3 := by
    exact_mod_cast (show n ≤ 4*k+3 by dsimp [k]; omega)
  have hkn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hδn : 1 ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hN.trans hnR)
  have hdiff : (n:ℝ)/4-k ≤ 1 := by linarith
  have hsum : (n:ℝ)/4+k ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := mul_le_mul_of_nonneg_right hdiff (by positivity : 0 ≤ (n:ℝ)/4+k)
  have hg := mul_le_mul_of_nonneg_right hδn (Nat.cast_nonneg (α := ℝ) n)
  calc
    _ ≤ (2:ℝ)^((k:ℝ)^2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [hs,hsum,hg]
    _ ≤ subgroupCountBenchmark n := by
      have h := pow_le_configuration_card (n/2) (decide (n%2=1))
      rw [Nat.div_div_eq_div_mul] at h
      rw [← Nat.cast_pow,Real.rpow_natCast,← card_configuration_eq_benchmark]
      exact_mod_cast h


private theorem benchmark_eq_profileWeight_sum (n : ℕ) :
    subgroupCountBenchmark n =
      (n.factorial : ℝ) * Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) *
        ∑ p ∈ profileFiber (n/2) (decide (n%2=1)), profileWeight p := by
  have hp : (decide (n%2=1)).toNat = n%2 := by
    have h := degree_from_rank_parity n
    omega
  unfold subgroupCountBenchmark
  dsimp only
  conv_lhs => rw [← hp,coeff_profile_series]

private theorem quadratic_le_card_binarySubspace (R : ℕ) :
    (2:ℝ)^((R:ℝ)^2/4-1/4) ≤
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) := by
  let j := R/2
  have hj : j ≤ R := Nat.div_le_self ..
  have he : (R:ℝ)^2/4-1/4 ≤ (((R-j)*j:ℕ):ℝ) := by
    have h : R = 2*j ∨ R = 2*j+1 := by dsimp [j]; omega
    rw [Nat.cast_mul,Nat.cast_sub hj]
    rcases h with h | h <;> push_cast [h] <;> ring_nf <;> norm_num
  calc
    _ ≤ (2:ℝ)^((((R-j)*j:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ ≤ (binaryRankCount R j : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast pow_le_binaryRankCount R j hj
    _ ≤ _ := by exact_mod_cast (Finite.card_subtype_le _)

/-- The exact benchmark pays for marking a fixed support. The quadratic
growth of the subspace count gives its linear saving at a fixed width. -/
theorem benchmark_pointing_le_of_half_difference (b w k : ℕ) (hk : b/2+k ≤ (b+w)/2) :
    ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b / subgroupCountBenchmark (b+w) ≤
      (4*(2:ℝ)^(((k:ℝ)+1)/4)) *
        (2*(((b+w:ℕ):ℝ)+1))^(w+2) * (2:ℝ)^(-((k:ℝ)/4)*b) := by
  let n := b+w
  let r := b/2
  let R := n/2
  let G (s : ℕ) : ℝ := Nat.card (Submodule (ZMod 2) (Fin s → ZMod 2))
  let A (m s : ℕ) : ℝ := ∑ p ∈ profileFiber s (decide (m%2=1)), profileWeight p
  let t : ℝ := 2*((n:ℝ)+1)
  let θ : ℝ := ((k:ℝ)+1)/4-((k:ℝ)/4)*b
  have hrR : r ≤ R := by dsimp [r,R,n]; omega
  have hd : R-r ≤ w := by dsimp [r,R,n]; omega
  have hRn : R ≤ n := Nat.div_le_self ..
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbR : b ≤ 2*r+1 := by dsimp [r]; omega
  have hkR : r+k ≤ R := hk
  have hθ : (r:ℝ)^2/4 ≤ θ + ((R:ℝ)^2/4-1/4) := by
    have hbR' : (b:ℝ) ≤ 2*r+1 := by exact_mod_cast hbR
    have hkR' : (r:ℝ)+(k:ℝ) ≤ R := by exact_mod_cast hkR
    have hs := pow_le_pow_left₀ (by positivity) hkR' 2
    have hb' := mul_le_mul_of_nonneg_left hbR' (Nat.cast_nonneg (α := ℝ) k)
    dsimp only [θ]
    nlinarith only [hs,hb',sq_nonneg (k:ℝ)]
  have hG : G r ≤ (4*((n:ℝ)+1))*(2:ℝ)^θ*G R := by
    calc
      _ ≤ (4*((r:ℝ)+1))*(2:ℝ)^((r:ℝ)^2/4) := card_binarySubspace_le_quadratic r
      _ ≤ (4*((n:ℝ)+1))*(2:ℝ)^(θ+((R:ℝ)^2/4-1/4)) := by
        apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ) (by positivity) (by positivity)
        gcongr
        exact hrR.trans hRn
      _ = (4*((n:ℝ)+1))*(2:ℝ)^θ*(2:ℝ)^((R:ℝ)^2/4-1/4) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (quadratic_le_card_binarySubspace R) (by positivity)
  have hA : A b r ≤ (2*t^(w+1))*A n R := by
    have h := profileWeight_sum_le_shifted r (R-r) (decide (b%2=1)) (decide (n%2=1))
    rw [Nat.add_sub_of_le hrR] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (profileWeight_sum_pos _ _).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pow_le_pow_left₀ (by positivity)
      (by dsimp [t]; linarith [show (R:ℝ) ≤ n by exact_mod_cast hRn]) _).trans
      (pow_le_pow_right₀ ht (Nat.succ_le_succ hd))
  have hdesc : (n.descFactorial w:ℝ) = (n.factorial:ℝ)/b.factorial := by
    apply (eq_div_iff (by positivity)).mpr
    have he := Nat.factorial_mul_descFactorial (n := n) (k := w) (by dsimp [n]; omega)
    have hnb : n-w = b := by dsimp [n]; omega
    rw [hnb,mul_comm] at he
    exact_mod_cast he
  have hApos : 0 < A n R := profileWeight_sum_pos _ _
  have hGpos : 0 < G R := by dsimp [G]; exact_mod_cast Nat.card_pos
  have hB : subgroupCountBenchmark b = (b.factorial:ℝ)*G r*A b r :=
    benchmark_eq_profileWeight_sum b
  have hN : subgroupCountBenchmark n = (n.factorial:ℝ)*G R*A n R :=
    benchmark_eq_profileWeight_sum n
  have hNpos : 0 < subgroupCountBenchmark n := by rw [hN]; positivity
  have hweight := mul_le_mul hG hA (profileWeight_sum_pos _ _).le
    (by positivity : 0 ≤ (4*((n:ℝ)+1))*(2:ℝ)^θ*G R)
  change (n.descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark n ≤ _
  apply (div_le_iff₀ hNpos).mpr
  rw [hdesc,hB,hN]
  calc
    _ = (n.factorial:ℝ)*(G r*A b r) := by field_simp
    _ ≤ (n.factorial:ℝ)*(((4*((n:ℝ)+1))*(2:ℝ)^θ*G R)*((2*t^(w+1))*A n R)) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by
      rw [show (2:ℝ)^θ = (2:ℝ)^((((k:ℝ)+1)/4))* (2:ℝ)^(-((k:ℝ)/4)*b) by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        dsimp [θ]
        ring]
      rw [show t^(w+2) = t^(w+1)*t from pow_succ ..]
      dsimp only [t,n]
      ring

/-- Marking a fixed support costs at least the saving from half its labels. -/
theorem benchmark_pointing_le (b w : ℕ) :
    ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b / subgroupCountBenchmark (b+w) ≤
      (4*(2:ℝ)^((((w/2:ℕ):ℝ)+1)/4)) *
        (2*(((b+w:ℕ):ℝ)+1))^(w+2) * (2:ℝ)^(-(((w/2:ℕ):ℝ)/4)*b) :=
  benchmark_pointing_le_of_half_difference b w (w/2) (by omega)

end Erdos1162
