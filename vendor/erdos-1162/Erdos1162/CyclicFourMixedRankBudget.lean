module

public import Erdos1162.SubspaceProduct
import all Erdos1162.BenchmarkPointingSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank budget for mixed cyclic-four profiles

For natural numbers `r, a, c, k, t, j` with `2c ≤ r` and `t < a`, `cyclicFour_mixedRankExponent_le`
bounds `k(r + a - 2j + t + j - k) + j(a + c + 16 - j)` by `(r + 2a - 1)²/4 + 91` in real arithmetic.
When also `j ≤ c`, `cyclicFour_mixedRankTerm_le` bounds the rank term including the count of
`j`-dimensional relation spaces by `4 · 2^(92 - (r + 2a)/2)` times the number of subspaces of
`𝔽₂^(r+2a)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- The rank loss from one forbidden pure relation leaves at most a constant
cost from the projected rank. -/
theorem cyclicFour_mixedRankExponent_le (r a c k t j : ℕ)
    (hc : 2*c ≤ r) (ht : t < a) :
    (k:ℝ)*((r:ℝ)+a-2*j+t+j-k) + (j:ℝ)*((a:ℝ)+c+16-j) ≤
      (((r:ℝ)+2*a)-1)^2/4 + 91 := by
  let R : ℝ := (r:ℝ)+2*a-1
  have hc' : (2:ℝ)*c ≤ r := by exact_mod_cast hc
  have ht' : (t:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt ht
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hleft : (r:ℝ)+a-2*j+t+j-k ≤ R-j-k := by
    dsimp only [R]
    linarith only [ht']
  have hright : (a:ℝ)+c+16-R/2 ≤ 33/2 := by
    dsimp only [R]
    linarith only [hc']
  have hprod := mul_le_mul_of_nonneg_left hright hj
  calc
    _ ≤ (k:ℝ)*(R-j-k) + (j:ℝ)*((a:ℝ)+c+16-j) :=
      add_le_add (mul_le_mul_of_nonneg_left hleft hk) le_rfl
    _ = R^2/4 + ((a:ℝ)+c+16-R/2)*j - 3/4*(j:ℝ)^2 - ((k:ℝ)-(R-j)/2)^2 := by
      ring
    _ ≤ R^2/4 + 91 := by
      nlinarith only [hprod, sq_nonneg ((j:ℝ)-11), sq_nonneg ((k:ℝ)-(R-j)/2)]

/-- After counting the projected relation space, each rank term has an
exponential gap from the full binary subspace count. -/
theorem cyclicFour_mixedRankTerm_le (r a c k t j : ℕ)
    (hc : 2*c ≤ r) (ht : t < a) (hj : j ≤ c) :
    (binaryRankCount c j:ℝ) *
        (2:ℝ)^((k:ℝ)*((r:ℝ)+a-2*j+t+j-k)+(j:ℝ)*((a:ℝ)+16)) ≤
      4*(2:ℝ)^(92-((r:ℝ)+2*a)/2)*
        Nat.card (Submodule (ZMod 2) (Fin (r+2*a) → ZMod 2)) := by
  let R : ℝ := (r:ℝ)+2*a
  have hG : (2:ℝ)^(R^2/4-1/4) ≤
      Nat.card (Submodule (ZMod 2) (Fin (r+2*a) → ZMod 2)) := by
    simpa only [R, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (quadratic_le_card_binarySubspace (r+2*a))
  have hB : (binaryRankCount c j:ℝ) ≤ 4*(2:ℝ)^((j:ℝ)*((c:ℝ)-j)) := by
    have hn : (binaryRankCount c j:ℝ) ≤ 4*(2:ℝ)^((c-j)*j) := by
      exact_mod_cast binaryRankCount_le_four_mul_pow c j
    rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hj, mul_comm ((c:ℝ)-j)] at hn
    exact hn
  have hE := cyclicFour_mixedRankExponent_le r a c k t j hc ht
  have hE' : (k:ℝ)*((r:ℝ)+a-2*j+t+j-k)+(j:ℝ)*((a:ℝ)+c+16-j) ≤
      (92-R/2)+(R^2/4-1/4) := by
    change _ ≤ (92-((r:ℝ)+2*a)/2)+(((r:ℝ)+2*a)^2/4-1/4)
    nlinarith only [hE]
  calc
    _ ≤ (4*(2:ℝ)^((j:ℝ)*((c:ℝ)-j))) *
        (2:ℝ)^((k:ℝ)*((r:ℝ)+a-2*j+t+j-k)+(j:ℝ)*((a:ℝ)+16)) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = 4*(2:ℝ)^((k:ℝ)*((r:ℝ)+a-2*j+t+j-k)+(j:ℝ)*((a:ℝ)+c+16-j)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 2
      ring
    _ ≤ 4*(2:ℝ)^((92-R/2)+(R^2/4-1/4)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hE') (by norm_num)
    _ = 4*(2:ℝ)^(92-R/2)*(2:ℝ)^(R^2/4-1/4) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

end Erdos1162

/-- info: 'Erdos1162.cyclicFour_mixedRankTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.cyclicFour_mixedRankTerm_le
