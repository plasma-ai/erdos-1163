module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolution of binary and odd nilpotent counts

`bounded_nilpotent_count_of_factor_counts` shows that if, for some `A, B ≥ 0`, the binary and odd
counts are at most `2^(b²/16 + A·b·log₂(b+2))` and `2^(b²/16 + B·b·log₂(b+2))`, and the total count
is at most `(b+1)^(3b)` times their convolution over `d₁ + d₂ ≤ b`, then the total is at most
`2^(b²/16 + (A+B+5)·b·log₂(b+2))`. Splitting the moved points between the two factors keeps the
leading counting exponent.
-/

public section

open scoped BigOperators

namespace Erdos1162

/-- Splitting the moved points between the binary and odd factors preserves
the leading counting exponent after restoring the labels. -/
theorem bounded_nilpotent_count_of_factor_counts {total binary odd : ℕ → ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hBinary : ∀ b, (binary b:ℝ) ≤ (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 (b+2)))
    (hOdd : ∀ b, (odd b:ℝ) ≤ (2:ℝ)^((b:ℝ)^2/16 + B*b*Real.logb 2 (b+2)))
    (hLabels : ∀ b, total b ≤ (b+1)^(3*b) *
      ∑ d ∈ (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun d => d.1+d.2 ≤ b),
        binary d.1 * odd d.2)
    (b : ℕ) :
    (total b:ℝ) ≤ (2:ℝ)^((b:ℝ)^2/16 + (A+B+5)*b*Real.logb 2 (b+2)) := by
  classical
  let D := (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun d => d.1+d.2 ≤ b)
  let L (j : ℕ) := Real.logb 2 ((j:ℝ)+2)
  let E := (b:ℝ)^2/16+(A+B)*b*L b
  have hL (j : ℕ) : 0 ≤ L j := by
    exact Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hmono {i j : ℕ} (h : i ≤ j) : L i ≤ L j := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast Nat.add_le_add_right h 2
  have hterm (a d : ℕ) (had : a+d ≤ b) : (binary a:ℝ)*odd d ≤ (2:ℝ)^E := by
    have ht : (a:ℝ)+(d:ℝ) ≤ b := by exact_mod_cast had
    have hquad : (a:ℝ)^2+(d:ℝ)^2 ≤ (b:ℝ)^2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) ht 2,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) d)]
    have hba : A*(a:ℝ)*L a ≤ (A+B)*(a:ℝ)*L b := by
      apply mul_le_mul _ (hmono (by omega)) (hL a) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)
    have hbd : B*(d:ℝ)*L d ≤ (A+B)*(d:ℝ)*L b := by
      apply mul_le_mul _ (hmono (by omega)) (hL d) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (add_nonneg hA hB)) (hL b)
    apply (mul_le_mul (hBinary a) (hOdd d) (by positivity) (by positivity)).trans
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change (a:ℝ)^2/16 + A*a*L a + ((d:ℝ)^2/16 + B*d*L d) ≤ E
    dsimp only [E]
    nlinarith only [hquad,hba,hbd,hs]
  have hcard : D.card ≤ (b+1)^2 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    simp only [Finset.card_product,Finset.card_range,pow_two]
  have hsum : ∑ d ∈ D, (binary d.1:ℝ)*odd d.2 ≤ ((b:ℝ)+1)^2*(2:ℝ)^E := by
    calc
      _ ≤ ∑ _d ∈ D, (2:ℝ)^E :=
        Finset.sum_le_sum fun d hd => hterm d.1 d.2 (Finset.mem_filter.mp hd).2
      _ = (D.card:ℝ)*(2:ℝ)^E := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hcost : ((b:ℝ)+1)^(3*b+2) ≤ (2:ℝ)^(5*(b:ℝ)*L b) := by
    by_cases hb : b = 0
    · simp [hb]
    have hpow : 3*b+2 ≤ 5*b := by omega
    calc
      _ ≤ ((b:ℝ)+2)^(3*b+2) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ ((b:ℝ)+2)^(5*b) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hpow
      _ = _ := by
        rw [mul_comm (5*(b:ℝ)),Real.rpow_mul (by norm_num),
          show (2:ℝ)^L b = (b:ℝ)+2 from Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          show 5*(b:ℝ) = ((5*b:ℕ):ℝ) by simp,Real.rpow_natCast]
  have h := hLabels b
  change total b ≤ (b+1)^(3*b)*∑ d ∈ D, binary d.1*odd d.2 at h
  calc
    _ ≤ ((b:ℝ)+1)^(3*b)*∑ d ∈ D, (binary d.1:ℝ)*odd d.2 := by exact_mod_cast h
    _ ≤ ((b:ℝ)+1)^(3*b)*(((b:ℝ)+1)^2*(2:ℝ)^E) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((b:ℝ)+1)^(3*b+2)*(2:ℝ)^E := by rw [pow_add,mul_assoc]
    _ ≤ (2:ℝ)^(5*(b:ℝ)*L b)*(2:ℝ)^E := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      dsimp [E,L]
      ring

/-- info: 'Erdos1162.bounded_nilpotent_count_of_factor_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_nilpotent_count_of_factor_counts

end Erdos1162
