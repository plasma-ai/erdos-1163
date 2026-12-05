module

public import Erdos1162.NormalWordOrderTransport
import Mathlib.Tactic.Ring

/-!
# Menu of chosen normal word histories

Defines `ChosenHistoryChainSystem` by requiring normal terms and a head of maximal priority among
the remaining positions at each step. `chosen_historyChainSystem` verifies these conditions for the
chosen key. For `t` factors of order at most `K`, `card_le_of_chosen_histories` bounds the subdirect
family count by a uniform bound on the admissible ordered history fibres times `t!·(t+1)^(2^K·t)`,
and `history_menu_le_log` bounds this factor by `2^((2^K+1)·b·log₂(b+2))` for `t ≤ b`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162.ActualNormalWordHistory

open scoped Classical

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

/-- A history chain system is admissible if each head maximizes the priority among the
positions still present. Each chain is in its original group. -/
structure ChosenHistoryChainSystem (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ) (R : ChainSystem F) : Prop where
  normal : ∀ i m, (R.chain i m).Normal
  maximal : ∀ m i : Fin t, m ≤ i →
    score i ⟨R.chain i m,normal i m⟩ ≤ score m ⟨R.chain m m,normal m m⟩

theorem chosen_historyChainSystem (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) :
    let q := chosenKey F score H
    ChosenHistoryChainSystem (fun i => F (q.1 i)) (fun i => score (q.1 i))
      ⟨fun i => q.2.chain (q.1 i), fun i => q.2.monotone_chain (q.1 i)⟩ := by
  let e := chosenOrder F score H
  refine ⟨fun i m => historyChainSystem_chain_normal F H e (e i) m,?_⟩
  intro m i hmi
  have hi : e i ∈ laterLabels e m.val := (mem_laterLabels e m.val (e i)).mpr (by simpa using hmi)
  have hp := chosenOrder_maximum F score H m hi
  unfold priority at hp
  exact_mod_cast hp

/-- One uniform bound over admissible ordered histories counts the original
word, with one charge for the whole history menu. -/
theorem card_le_of_chosen_histories [∀ i, Finite (F i)]
    (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ) (K : ℕ) (B : ℝ) (hB₀ : 0 ≤ B)
    (hK : ∀ i, Nat.card (F i) ≤ K)
    (hB : ∀ (e : Equiv.Perm (Fin t)) (R : ChainSystem (fun i => F (e i))),
      ChosenHistoryChainSystem (fun i => F (e i)) (fun i => score (e i)) R →
      (Nat.card {J : SubdirectFamily (fun i => F (e i)) //
        historyChainSystem (fun i => F (e i)) J 1 = R} : ℝ) ≤ B) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤ (t.factorial*(t+1)^((2^K)*t) : ℕ)*B := by
  apply card_le_of_history_fibres F (chosenKey F score) K B hB₀ hK
  intro q
  by_cases h : Nonempty {H : SubdirectFamily F // chosenKey F score H = q}
  · obtain ⟨H⟩ := h
    have hq := chosen_historyChainSystem F score H.val
    change ChosenHistoryChainSystem (fun i => F ((chosenKey F score H.val).1 i))
      (fun i => score ((chosenKey F score H.val).1 i))
      ⟨fun i => (chosenKey F score H.val).2.chain ((chosenKey F score H.val).1 i),
        fun i => (chosenKey F score H.val).2.monotone_chain ((chosenKey F score H.val).1 i)⟩ at hq
    rw [H.property] at hq
    exact (show (Nat.card {H : SubdirectFamily F // chosenKey F score H = q} : ℝ) ≤
      Nat.card {J : SubdirectFamily (fun i => F (q.1 i)) //
        historyChainSystem (fun i => F (q.1 i)) J 1 =
          ⟨fun i => q.2.chain (q.1 i), fun i => q.2.monotone_chain (q.1 i)⟩} by
      exact_mod_cast Nat.card_le_card_of_injective _ (reorderHistoryFibre_injective F score q)).trans
        (hB q.1 ⟨fun i => q.2.chain (q.1 i), fun i => q.2.monotone_chain (q.1 i)⟩ hq)
  · let : IsEmpty {H : SubdirectFamily F // chosenKey F score H = q} := not_nonempty_iff.mp h
    simpa using hB₀

/-- The whole order and normal-chain menu contributes only a constant times
the degree times its logarithm. -/
theorem history_menu_le_log (K t b : ℕ) (ht : t ≤ b) :
    ((t.factorial*(t+1)^((2^K)*t) : ℕ) : ℝ) ≤
      (2:ℝ)^(((2^K : ℕ)+1)*(b:ℝ)*Real.logb 2 ((b:ℝ)+2)) := by
  have hmenu : t.factorial*(t+1)^((2^K)*t) ≤ (b+2)^((2^K+1)*b) := by
    calc
      _ ≤ (t+1)^t*(t+1)^((2^K)*t) := Nat.mul_le_mul_right _
        (t.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
      _ = (t+1)^((2^K+1)*t) := by rw [← pow_add]; congr 1; ring
      _ ≤ (b+2)^((2^K+1)*t) := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ ht)
  apply (show _ ≤ (((b+2)^((2^K+1)*b) : ℕ) : ℝ) by exact_mod_cast hmenu).trans_eq
  calc
    _ = ((b:ℝ)+2)^((2^K+1)*b : ℕ) := by push_cast; rfl
    _ = (2:ℝ)^(((2^K : ℕ)+1)*(b:ℝ)*Real.logb 2 ((b:ℝ)+2)) := by
      rw [show (((2^K : ℕ)+1)*(b:ℝ)*Real.logb 2 ((b:ℝ)+2)) =
          Real.logb 2 ((b:ℝ)+2) * ↑((2^K+1)*b : ℕ) by push_cast; ring]
      rw [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_natCast]

end Erdos1162.ActualNormalWordHistory

/-- info: 'Erdos1162.ActualNormalWordHistory.card_le_of_chosen_histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ActualNormalWordHistory.card_le_of_chosen_histories
