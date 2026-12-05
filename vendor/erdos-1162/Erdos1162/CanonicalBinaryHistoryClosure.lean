module

public import Erdos1162.CanonicalBinaryHistoryBound
public import Erdos1162.ActualFixedHistoryCount
import Mathlib.Tactic.Ring

/-!
# Closing the canonical binary history recurrence

`BinaryChosenLocalCount C D` asserts the local dichotomy at each stage of a chosen history of total
degree at most `B`: the word is terminal, or the next literal quotient epimorphisms are counted with
polynomial cost `(B + 2)^D`. Assuming it with `D ≥ 0`, `binary_chosen_history_of_local_count`
iterates the fixed-history recurrence to get `BinaryChosenHistoryBound C (D + 3 + 2^(2^C) + C²)`,
keeping the quadratic exponent, and `canonical_binary_fixed_word_of_local_count` deduces
`CanonicalBinaryFixedWordBound` with the further history-menu cost `2^(C!) + 1`.
-/

public section

set_option autoImplicit false

open Equiv
open scoped BigOperators

namespace Erdos1162

open ActualNormalWordHistory

/-- Stopping at a terminal word or counting the next literal quotient
epimorphisms with a uniform polynomial cost is enough at each stage. -/
@[expose] def BinaryChosenLocalCount (C : ℕ) (D : ℝ) : Prop :=
  ∀ (B : ℕ) {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i m, (R.chain i m).Normal),
    ChosenHistoryChainSystem (fun i => ↥(U i)) (fun i => Erdos1162.priority (n i) (U i)) R →
    (∀ i, 0 < n i) → (∀ i, n i ≤ C) → (∀ i, IsPGroup 2 (U i)) →
    (∀ i x y, ∃ g : U i, g.val x = y) → (∑ i, n i) ≤ B →
    TerminalCaseI (fun i => ↥(U i)) n R (fun i => hR i 0) ∨
      PositiveEpiBound (fun i => ↥(U i)) n R (fun i => hR i 0) (((B:ℝ)+2)^D)

private theorem binary_chosen_suffix {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ChosenHistoryChainSystem (fun i => ↥(U i)) (fun i => Erdos1162.priority (n i) (U i)) R) :
    ChosenHistoryChainSystem (fun (i : Fin t) => ↥(U i.succ))
      (fun i => Erdos1162.priority (n i.succ) (U i.succ))
      (suffixChainSystem (fun i => ↥(U i)) R) := by
  refine ⟨fun i m => hR.normal i.succ m.succ,?_⟩
  intro m i hmi
  exact hR.maximal m.succ i.succ (by exact Nat.succ_le_succ hmi)

/-- Iterating the fixed-history recurrence retains the physical quadratic
exponent. Its terminal cost and the positive-step polynomial enter the
same uniform degree-times-logarithm error. -/
theorem binary_chosen_history_of_local_count {C : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (h : BinaryChosenLocalCount C D) :
    BinaryChosenHistoryBound C (D+(3+2^(2^C)+C^2 : ℕ)) := by
  intro t n U b R hb hsum hpos hcut hU htrans hChosen
  let P := ((b:ℝ)+2)^D
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) b]) hD
  have ht : t ≤ b := by
    rw [← hsum]
    calc
      _ = ∑ _i : Fin t, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hpos i)
  have hcount := card_fixed_history C b P hP
    (fun n U R => ChosenHistoryChainSystem (fun i => ↥(U i)) (fun i => Erdos1162.priority (n i) (U i)) R ∧
      ∀ i x y, ∃ g : U i, g.val x = y)
    (fun n U R hR => ⟨binary_chosen_suffix n U R hR.1,fun i => hR.2 i.succ⟩)
    (fun n U R hR ha hpos hcut hU hB => h b n U R hR ha.1 hpos hcut hU ha.2 hB)
    t n U R hChosen.normal ⟨hChosen,htrans⟩ hpos hcut hU hsum.le
  rw [Nat.card_congr (canonicalFibreEquiv (fun i => ↥(U i)) R)]
  apply hcount.trans
  have hpow : P^t = (2:ℝ)^(D*(t:ℝ)*Real.logb 2 ((b:ℝ)+2)) := by
    dsimp [P]
    rw [show D*(t:ℝ)*Real.logb 2 ((b:ℝ)+2) =
      Real.logb 2 ((b:ℝ)+2)*D*t by ring]
    rw [Real.rpow_mul (by norm_num),Real.rpow_natCast,Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [hpow,← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold quadraticCost terminalError
  rw [hsum]
  have ht' : (t:ℝ) ≤ b := by exact_mod_cast ht
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ (b:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) b])
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hD) hl]

/-- The canonical binary counting leaf is reduced to the actual local
dichotomy and its uniform polynomial epimorphism loss. -/
theorem canonical_binary_fixed_word_of_local_count {C : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (h : BinaryChosenLocalCount C D) :
    CanonicalBinaryFixedWordBound C
      (D+(3+2^(2^C)+C^2 : ℕ)+((2^C.factorial : ℕ)+1)) :=
  canonical_binary_fixed_word_of_chosen_history (binary_chosen_history_of_local_count hD h)

end Erdos1162

/-- info: 'Erdos1162.canonical_binary_fixed_word_of_local_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.canonical_binary_fixed_word_of_local_count
