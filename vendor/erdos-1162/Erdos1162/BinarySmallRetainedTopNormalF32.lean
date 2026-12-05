module

public import Erdos1162.BinaryDegreeThirtyTwoSmallDerivedNormalF
import Mathlib.Tactic

/-!
# Normal-F packet over a small retained top in degree 32

Let `Q = G ⧸ N` with `|G| ≤ 2^22` and a surjection `f` from `Q` onto a group of order at most `128`.
`degreeThirtyTwo_small_retained_top_packet` assumes `|Z(Q)| ≤ 256`, strengthened to `16` when
`|ker f| > 256` and to `2` when also `N` is trivial. For `0 ≤ e ≤ 5/4`, if the abelianization of `Q`
has order at least `512` and at least `1024` when `e > 1`, some normal subgroup `V` of `Q` satisfies
`commutatorLog V + e · centralizerLog V ≤ 16` and `centralizerLog V ≤ 8`.
-/

public section

set_option autoImplicit false

namespace Erdos1162.BinaryNormalF

/-- Comparing the exact group order with the abelianization lower bound
bounds the order of the derived subgroup. -/
theorem commutator_card_le_of_card_and_abelianization_lower {Q : Type} [Group Q] [Finite Q]
    (a b : ℕ) (ha : a ≤ Nat.card (Abelianization Q)) (hb : Nat.card Q ≤ a*b) (hapos : 0 < a) :
    Nat.card (commutator Q) ≤ b := by
  have h := (commutator Q).card_mul_index
  change Nat.card (commutator Q) * Nat.card (Abelianization Q) = Nat.card Q at h
  have h' := Nat.mul_le_mul_left (Nat.card (commutator Q)) ha
  rw [h] at h'
  exact Nat.le_of_mul_le_mul_right (h'.trans (by simpa only [Nat.mul_comm] using hb)) hapos

private theorem degreeThirtyTwo_packet_of_logs_budget {Q : Type} [Group Q] [Finite Q]
    (d z : ℕ) (hd : Nat.card (commutator Q) ≤ 2^d) (hz : Nat.card (Subgroup.center Q) ≤ 2^z)
    (hz8 : z ≤ 8) {e : ℝ} (he0 : 0 ≤ e) (hBudget : (d : ℝ) + e*z ≤ 16) :
    ∃ V : Subgroup Q, V.Normal ∧ commutatorLog V + e*centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  obtain ⟨hD,hZ⟩ := top_logs_le_of_card_bounds hd hz
  exact ⟨⊤,inferInstance,
    (add_le_add hD (mul_le_mul_of_nonneg_left hZ he0)).trans hBudget,
    hZ.trans (by exact_mod_cast hz8)⟩

/-- A pair top of order at most 128 gives both Normal-F coefficients once
the center lies in the surviving pair kernel in the large-section branch. -/
theorem degreeThirtyTwo_small_retained_top_packet {G H : Type} [Group G] [Finite G]
    [Group H] [Finite H] (N : Subgroup G) [N.Normal]
    (f : G ⧸ N →* H) (hf : Function.Surjective f) (hH : Nat.card H ≤ 128)
    (hG : Nat.card G ≤ 4194304)
    (hAb : 512 ≤ Nat.card (Abelianization (G ⧸ N)))
    (hCenter : Nat.card (Subgroup.center (G ⧸ N)) ≤ 256)
    (hLarge : 256 < Nat.card f.ker → Nat.card (Subgroup.center (G ⧸ N)) ≤ 16)
    (hTrivial : N = ⊥ → 256 < Nat.card f.ker → Nat.card (Subgroup.center (G ⧸ N)) ≤ 2)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4)
    (hAb10 : 1 < e → 1024 ≤ Nat.card (Abelianization (G ⧸ N))) :
    ∃ V : Subgroup (G ⧸ N), V.Normal ∧ commutatorLog V + e*centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let Q := G ⧸ N
  by_cases hSmall : Nat.card f.ker ≤ 256
  · have hQ : Nat.card Q ≤ 32768 :=
      (Subgroup.card_ker_mul_card_of_surjective hf).symm.le.trans (Nat.mul_le_mul hSmall hH)
    have hD := commutator_card_le_of_card_and_abelianization_lower 512 64 hAb hQ (by decide)
    exact degreeThirtyTwo_top_packet_of_card_bounds hD hCenter he0 he
  have hLarge' : 256 < Nat.card f.ker := Nat.lt_of_not_ge hSmall
  have hSize := N.card_mul_index
  change Nat.card N * Nat.card Q = Nat.card G at hSize
  by_cases hBot : N = ⊥
  · have hQ : Nat.card Q ≤ 4194304 := by
      rw [hBot,Subgroup.card_bot,one_mul] at hSize
      exact hSize.le.trans hG
    have hD := commutator_card_le_of_card_and_abelianization_lower 512 8192 hAb hQ (by decide)
    exact degreeThirtyTwo_packet_of_logs_budget 13 1 hD (hTrivial hBot hLarge') (by decide) he0 (by norm_num; linarith)
  have hN2 : 2 ≤ Nat.card N := N.one_lt_card_iff_ne_bot.mpr hBot
  have hQ : Nat.card Q ≤ 2097152 := by
    have h := Nat.mul_le_mul_right (Nat.card Q) hN2
    omega
  by_cases he1 : e ≤ 1
  · have hD := commutator_card_le_of_card_and_abelianization_lower 512 4096 hAb hQ (by decide)
    exact degreeThirtyTwo_packet_of_logs_budget 12 4 hD (hLarge hLarge') (by decide) he0 (by norm_num; linarith)
  · have hD := commutator_card_le_of_card_and_abelianization_lower 1024 2048
      (hAb10 (lt_of_not_ge he1)) hQ (by decide)
    exact degreeThirtyTwo_packet_of_logs_budget 11 4 hD (hLarge hLarge') (by decide) he0 (by norm_num; linarith)

end Erdos1162.BinaryNormalF
