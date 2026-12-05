module

public import Erdos1162.NormalSubgroupPriority
public import Erdos1162.CanonicalBinaryWordCount
public import Erdos1162.NormalWordHistoryMenu
import Mathlib.Tactic.Ring

/-!
# Canonical binary word bound from chosen histories

`BinaryChosenHistoryBound C A` asserts the bound `2^(b²/16 + A b log₂(b + 2) + 4)` on the number of
subdirect subgroups with a prescribed chosen history, for transitive 2-groups on `Fin (n i)` with
`n i ≤ C` and total degree `b`. Assuming it, `canonical_binary_fixed_word_of_chosen_history` sums
over a single history menu to get `CanonicalBinaryFixedWordBound C (A + 2^(C!) + 1)`, with the same
quadratic term.
-/

public section

set_option autoImplicit false

open Equiv
open scoped BigOperators

namespace Erdos1162

open ActualNormalWordHistory

/-- The fixed-history estimate on literal numbered binary actions. A
chosen history specifies the normal kernels at every surviving position. -/
@[expose] def BinaryChosenHistoryBound (C : ℕ) (A : ℝ) : Prop :=
  ∀ {t : ℕ} (n : Fin t → ℕ) (U : ∀ i, Subgroup (Perm (Fin (n i)))) {b : ℕ}
    (R : ChainSystem (fun i => ↥(U i))),
    1 ≤ b → (∑ i, n i) = b → (∀ i, 0 < n i) → (∀ i, n i ≤ C) →
    (∀ i, IsPGroup 2 (U i)) → (∀ i x y, ∃ g : U i, g.val x = y) →
    ChosenHistoryChainSystem (fun i => ↥(U i)) (fun i => Erdos1162.priority (n i) (U i)) R →
    (Nat.card {H : SubdirectFamily (fun i => ↥(U i)) //
      historyChainSystem (fun i => ↥(U i)) H 1 = R} : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)

/-- A single history menu converts the chosen-history estimate to the
canonical fixed-list estimate with the same quadratic term. -/
theorem canonical_binary_fixed_word_of_chosen_history {C : ℕ} {A : ℝ}
    (h : BinaryChosenHistoryBound C A) :
    CanonicalBinaryFixedWordBound C (A+((2^C.factorial : ℕ)+1)) := by
  intro t n U b hb hsum hpos hcut hU htrans
  have hK (i : Fin t) : Nat.card (U i) ≤ C.factorial := by
    apply (U i).card_le_card_group.trans
    rw [Nat.card_perm,Nat.card_fin]
    exact Nat.factorial_le (hcut i)
  have ht : t ≤ b := by
    rw [← hsum]
    calc
      _ = ∑ _i : Fin t, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hpos i)
  let R := (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)
  have hcard := card_le_of_chosen_histories (fun i => ↥(U i))
    (fun i => Erdos1162.priority (n i) (U i)) C.factorial R (by positivity) hK
  apply (hcard ?_).trans
  · apply (mul_le_mul_of_nonneg_right (history_menu_le_log C.factorial t b ht)
      (show 0 ≤ R by positivity)).trans_eq
    dsimp [R]
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  · intro e H he
    have hsum' : (∑ i : Fin t, n (e i)) = b :=
      (Fintype.sum_equiv e (fun i => n (e i)) n (fun _ => rfl)).trans hsum
    exact h (fun i => n (e i)) (fun i => U (e i)) H hb hsum'
      (fun i => hpos (e i)) (fun i => hcut (e i)) (fun i => hU (e i))
      (fun i => htrans (e i)) he

end Erdos1162

/-- info: 'Erdos1162.canonical_binary_fixed_word_of_chosen_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.canonical_binary_fixed_word_of_chosen_history
