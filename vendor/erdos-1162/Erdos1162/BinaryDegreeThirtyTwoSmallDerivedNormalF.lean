module

public import Erdos1162.QuotientLogarithms
public import Erdos1162.BinarySmallTopCenterBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Degree-thirty-two packets for small derived subgroups

For `0 ≤ e ≤ 5/4`, the whole group supplies the degree-32 packet when `|Q'| ≤ 64` and
`|Z(Q)| ≤ 256`. `degreeThirtyTwo_packet_of_small_derived` gives the packet for a nonabelian 2-group
with `|Q'| ≤ 4` and `|Qᵃᵇ| ≤ 512`, including nonabelian quotients with derived order at most four
when the source abelianization has order at most 512. Under the weaker bound `|Qᵃᵇ| ≤ 1024`, the
center has order at most 256 or one of two exact boundary profiles holds.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.BinaryNormalF

open scoped commutatorElement

/-- The logarithms of the full subgroup read directly from the sizes of
the derived subgroup and the center. -/
theorem top_logs_le_of_card_bounds {Q : Type*} [Group Q] [Finite Q] {d z : ℕ}
    (hD : Nat.card (commutator Q) ≤ 2^d) (hZ : Nat.card (Subgroup.center Q) ≤ 2^z) :
    commutatorLog (⊤ : Subgroup Q) ≤ d ∧ centralizerLog (⊤ : Subgroup Q) ≤ z := by
  constructor
  · rw [commutatorLog_le_iff, ← commutator_def]
    exact hD
  · rw [centralizerLog_le_iff, Subgroup.coe_top, Subgroup.centralizer_univ]
    exact hZ

/-- The full group supplies the degree-32 packet when its center has at
most 256 elements and its derived subgroup has at most 64 elements. -/
theorem degreeThirtyTwo_top_packet_of_card_bounds {Q : Type*} [Group Q] [Finite Q]
    (hD : Nat.card (commutator Q) ≤ 64) (hZ : Nat.card (Subgroup.center Q) ≤ 256)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4) :
    ∃ F : Subgroup Q, F.Normal ∧ commutatorLog F + e*centralizerLog F ≤ 16 ∧ centralizerLog F ≤ 8 := by
  obtain ⟨hd,hz⟩ := top_logs_le_of_card_bounds (Q := Q) (d := 6) (z := 8) hD hZ
  refine ⟨⊤,inferInstance,?_ ,hz⟩
  calc
    _ ≤ 6 + e*8 := add_le_add hd (mul_le_mul_of_nonneg_left hz he0)
    _ ≤ 16 := by linarith

/-- A nonabelian binary group with derived order at most four and
abelianization order at most 512 supplies either degree-32 coefficient. -/
theorem degreeThirtyTwo_packet_of_small_derived {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (hQnon : ¬ IsMulCommutative Q)
    (hD : Nat.card (commutator Q) ≤ 4) (hAb : Nat.card (Abelianization Q) ≤ 512)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4) :
    ∃ F : Subgroup Q, F.Normal ∧ commutatorLog F + e*centralizerLog F ≤ 16 ∧ centralizerLog F ≤ 8 := by
  have hZ := two_mul_card_center_le_card_abelianization hQ hD hQnon
  exact degreeThirtyTwo_top_packet_of_card_bounds (hD.trans (by decide)) (by omega) he0 he

/-- A bound on the original abelianization also bounds the abelianization
of the quotient by any normal subgroup. -/
theorem degreeThirtyTwo_quotient_packet_of_small_derived {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal]
    (hQnon : ¬ ∀ x y : G ⧸ N, x*y = y*x)
    (hD : Nat.card (commutator (G ⧸ N)) ≤ 4) (hAb : Nat.card (Abelianization G) ≤ 512)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4) :
    ∃ F : Subgroup (G ⧸ N), F.Normal ∧
      commutatorLog F + e*centralizerLog F ≤ 16 ∧ centralizerLog F ≤ 8 := by
  let q := QuotientGroup.mk' N
  have hAbMap : Function.Surjective (Abelianization.map q) := by
    refine Function.Surjective.of_comp (g := Abelianization.of) ?_
    have hcomp : Abelianization.map q ∘ Abelianization.of = Abelianization.of ∘ q := by
      funext x
      exact Abelianization.map_of q x
    rw [hcomp]
    exact (QuotientGroup.mk'_surjective (commutator (G ⧸ N))).comp
      (QuotientGroup.mk'_surjective N)
  let : Finite (Abelianization G) := Finite.of_surjective Abelianization.of
    (QuotientGroup.mk'_surjective (commutator G))
  have hAbQ := (Nat.card_le_card_of_surjective _ hAbMap).trans hAb
  exact degreeThirtyTwo_packet_of_small_derived (hG.to_quotient N)
    (fun h => hQnon h.is_comm.comm) hD hAbQ he0 he

/-- In the small-derived range, a center too large for the degree-32
packet forces one of two exact group profiles. -/
theorem degreeThirtyTwo_small_derived_center_or_boundary {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (hQnon : ¬ IsMulCommutative Q)
    (hD : Nat.card (commutator Q) ≤ 4) (hAb : Nat.card (Abelianization Q) ≤ 1024) :
    Nat.card (Subgroup.center Q) ≤ 256 ∨
      Nat.card (Abelianization Q) = 1024 ∧ Nat.card (Subgroup.center Q) = 512 ∧
        ((Nat.card (commutator Q) = 2 ∧ (Subgroup.center Q).index = 4) ∨
          (Nat.card (commutator Q) = 4 ∧ (Subgroup.center Q).index = 8)) := by
  by_cases hZ : Nat.card (Subgroup.center Q) ≤ 256
  · exact Or.inl hZ
  · have hcenter := two_mul_card_center_le_card_abelianization hQ hD hQnon
    obtain ⟨k,hk⟩ := (hQ.to_subgroup (Subgroup.center Q)).exists_card_eq
    have hk9 : 9 ≤ k := by
      by_contra! hs
      apply hZ
      rw [hk]
      exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 8 by omega)).trans (by decide)
    have hc512 : 512 ≤ Nat.card (Subgroup.center Q) := by
      rw [hk]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk9
    have hcEq : Nat.card (Subgroup.center Q) = 512 := by omega
    have hAbEq : Nat.card (Abelianization Q) = 1024 := by omega
    have hcard := (commutator Q).card_eq_card_quotient_mul_card_subgroup
    change Nat.card Q = Nat.card (Abelianization Q) * Nat.card (commutator Q) at hcard
    have hi := (Subgroup.center Q).card_mul_index
    rw [hAbEq] at hcard
    rw [hcEq,hcard] at hi
    have hIndex : (Subgroup.center Q).index = 2 * Nat.card (commutator Q) := by omega
    have hIndex4 := four_le_index_center_of_not_isMulCommutative hQnon
    have hd2 : 2 ≤ Nat.card (commutator Q) := by omega
    obtain ⟨d,hd⟩ := (hQ.to_subgroup (commutator Q)).exists_card_eq
    have hdhi : d ≤ 2 := by
      by_contra! hs
      have hpow : 8 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs
      omega
    have hdlo : 1 ≤ d := by
      by_contra! hs
      have hpow : 2^d ≤ 1 := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show d ≤ 0 by omega)).trans (by decide)
      omega
    refine Or.inr ⟨hAbEq,hcEq,?_⟩
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · norm_num at hd
      exact Or.inl ⟨hd,by rw [hIndex,hd]⟩
    · norm_num at hd
      exact Or.inr ⟨hd,by rw [hIndex,hd]⟩

end Erdos1162.BinaryNormalF
