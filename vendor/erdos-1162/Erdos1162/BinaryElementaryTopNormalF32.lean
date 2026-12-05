module

public import Erdos1162.ElementarySixteenBlockNormalGeneration
public import Erdos1162.BinaryDegreeThirtyTwoSmallDerivedNormalF
public import Erdos1162.DegreeThirtyTwoUnitWitness
import Mathlib.Tactic

/-!
# Normal-F in degree thirty-two over an elementary sixteen-block top

`binary_pow_rank_le_card_abelianization` gives `2^(rank G) ≤ |Gᵃᵇ|` for a finite 2-group. For a
2-group of rank at least nine with a transitive elementary abelian top on sixteen pair blocks, for
each `0 ≤ e ≤ 5/4`, `elementary_top_normalF32` gives each nonabelian quotient a normal subgroup `V`
satisfying `commutatorLog V + e · centralizerLog V ≤ 16` and `centralizerLog V ≤ 8`. Specializing to
coefficient one yields `degreeThirtyTwo_elementary_rank_nine_normalF`.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The binary Frattini index is a lower bound for the order of the
original abelianization. -/
theorem binary_pow_rank_le_card_abelianization {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : 2^Group.rank G ≤ Nat.card (Abelianization G) := by
  let D := relativeBurnsideDenominator (⊤ : Subgroup G)
  let : Group.IsNilpotent G := hG.isNilpotent
  have hC : commutator G ≤ D := commutator_le_relativeBurnsideDenominator ⊤ ⊤
  have he := relativeBurnside_relIndex_eq_pow_normalGen hG (⊤ : Subgroup G)
  rw [Subgroup.relIndex_top_right,normalGenerationNumber_top_eq_rank] at he
  have h := Nat.le_of_dvd (Nat.card_pos (α := G ⧸ commutator G))
    (Subgroup.index_dvd_of_le hC)
  exact he ▸ h

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

/-- Both excess coefficients for an elementary sixteen-point pair top follow
from the center bound and the order bound on the original derived subgroup. -/
theorem elementary_top_normalF32 (hU : IsPGroup 2 U) (hrank : 9 ≤ Group.rank U)
    (hpow : ∀ t : F.blockPerm.range, t^2 = 1) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b=b*a) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧
      commutatorLog V + e*centralizerLog V ≤ 16 ∧
      centralizerLog V ≤ 8 := by
  have hsq (u : U) : (F.blockPerm u)^2 = 1 := congrArg Subtype.val (hpow (F.blockPerm.rangeRestrict u))
  have hTop := F.card_top_range_of_elementary (0 : Fin 16) hsq
  rw [Nat.card_fin] at hTop
  have hK := F.rank_nine_elementary_kernel_card_le_2048 (by simp) hU hrank hsq
  have hZ := F.card_center_quotient_le_two_pow_eight_of_elementary_sixteen hU hsq hK N hnonab
  have hSize := Subgroup.card_ker_mul_card_range F.blockPerm
  change Nat.card F.blockKernel * Nat.card F.blockPerm.range = Nat.card U at hSize
  rw [hTop] at hSize
  have hAb : 512 ≤ Nat.card (Abelianization U) :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hrank).trans
      (binary_pow_rank_le_card_abelianization hU)
  have hDerived := (commutator U).card_mul_index
  change Nat.card (commutator U) * Nat.card (Abelianization U) = Nat.card U at hDerived
  have hDerivedAb := Nat.mul_le_mul_left (Nat.card (commutator U)) hAb
  rw [hDerived] at hDerivedAb
  have hD : Nat.card (commutator U) ≤ 64 := by omega
  have hQ : Nat.card (commutator (U ⧸ N)) ≤ 64 := by
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
    exact (Nat.le_of_dvd Nat.card_pos ((commutator U).card_map_dvd (QuotientGroup.mk' N))).trans hD
  exact BinaryNormalF.degreeThirtyTwo_top_packet_of_card_bounds hQ hZ he0 he

end CyclicBlockCoordinates

namespace BinaryNormalF

/-- The elementary-top cell of the degree-thirty-two excess-one dispatcher. -/
theorem degreeThirtyTwo_elementary_rank_nine_normalF : ElementaryRankNineUnitWitness := by
  intro G hG _ hrank F hF hsq N _ _ hnonab
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  have hpow (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq u)
  simpa only [HasUnitWitness,one_mul] using F.elementary_top_normalF32 hG hrank.ge hpow N hnonab
    (e := 1) (by norm_num) (by norm_num)

end BinaryNormalF

end Erdos1162
