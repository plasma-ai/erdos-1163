module

public import Erdos1162.DegreeSixteenNormalSubgroups
public import Erdos1162.BinaryExtraspecialNormalFUnit
public import Erdos1162.RegularDegreeSixteenExcessOneNormalF
public import Erdos1162.BinarySmallPairTopNormalF
public import Erdos1162.BinaryHighTopNormalF
import Mathlib.Tactic

/-!
# Normal-F target in degree sixteen

In a transitive 2-group of degree sixteen with excess one, the rank is five and only the whole group
exceeds the quarter bound (`degreeSixteen_excess_one_rank_and_only_whole`). After the regular,
extraspecial and small-top packets, `normalFTarget_degree_sixteen_of_large_top` reduces the
degree-sixteen Normal-F target to rank-five actions with block top larger than 32 and abelianization
of order 32, and `normalFTarget_degree_sixteen` proves `QuotientLogBoundAtDegree 16`.
-/

public section

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

/-- Only the whole group exceeds the quarter bound in a degree-sixteen
excess-one action, and the ordinary rank is exactly five. -/
theorem degreeSixteen_excess_one_rank_and_only_whole
    (G : Subgroup (Perm (Fin 16))) [IsPretransitive G (Fin 16)]
    (hG : IsPGroup 2 G) (hexcess : HasExcess G 16 1) : Group.rank G = 5 ∧
      ∀ N : Subgroup G, N.Normal → (16 : ℝ)/4 < normalGenerationNumber N → N = ⊤ := by
  let : Group.IsNilpotent G := hG.isNilpotent
  have htop := hexcess.2 (⊤ : Subgroup G) inferInstance
  rw [normalGenerationNumber_top_eq_rank] at htop
  norm_num at htop
  have hRank : Group.rank G ≤ 5 := by exact_mod_cast htop
  have hOnly (N : Subgroup G) (hN : N.Normal) (hn : (16 : ℝ)/4 < normalGenerationNumber N) : N = ⊤ := by
    let : N.Normal := hN
    by_contra! hproper
    norm_num at hn
    have h := six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
      hG inferInstance (Nat.card_fin 16) N hproper hn
    omega
  obtain ⟨M,hM,hm⟩ := hexcess.1
  have hhigh : (16 : ℝ)/4 < normalGenerationNumber M := by rw [hm]; norm_num
  rw [hOnly M hM hhigh,normalGenerationNumber_top_eq_rank] at hm
  norm_num at hm
  exact ⟨by exact_mod_cast hm,hOnly⟩

/-- Exact degree-sixteen Normal-F reduces to the rank-five large actual top,
after applying the original regular, extraspecial and small-top packets. -/
theorem normalFTarget_degree_sixteen_of_large_top
    (hLarge : ∀ (G : Subgroup (Perm (Fin 16))) [IsPretransitive G (Fin 16)]
      (F : CyclicBlockCoordinates G 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)],
      IsPGroup 2 G → 32 < Nat.card F.blockPerm.range → Group.rank G = 5 →
      Nat.card (Abelianization G) = 32 → ∀ (N : Subgroup G) [N.Normal],
      N ≤ commutator G → (¬ ∀ a b : G ⧸ N, a*b=b*a) →
      ∃ V : Subgroup (G ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4) :
    QuotientLogBoundAtDegree 16 := by
  intro G hG htrans i hi hexcess N hN hnonab hquot
  let : IsPretransitive G (Fin 16) := ⟨htrans⟩
  let : N.Normal := hN
  have hHalf : ((16 : ℕ) : ℝ)/2 = 8 := by norm_num
  have hQuarter : ((16 : ℕ) : ℝ)/4 = 4 := by norm_num
  rcases hi with rfl | rfl
  · obtain ⟨hr,hOnly⟩ := degreeSixteen_excess_one_rank_and_only_whole G hG hexcess
    obtain ⟨F,hF⟩ := exists_transitive_binary_frame_fin G hG 8 (by decide) (by simp)
    let : IsPretransitive F.blockPerm.range (Fin 8) := hF
    have hRank := hquot rfl
    have hExp := abelianization_sq_eq_one_of_excess_one hG hexcess hOnly
    have hPacket : ∃ V : Subgroup (G ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
      by_cases hsq : ∀ g : G, (F.blockPerm g)^2 = 1
      · exact F.regular_excess_one_normalF_packet hG hsq hexcess hOnly N hnonab hRank
      · by_cases htopRank : 4 ≤ Group.rank F.blockPerm.range
        · have hp := hG.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
          obtain ⟨e,he⟩ := degreeEight_four_le_rank_conj_finBlock F.blockPerm.range hp htopRank
          let E := F.reindex e
          let : IsPretransitive E.blockPerm.range (Fin 8) := (F.isPretransitive_reindex_iff e).mpr hF
          have hE : E.blockPerm.range = ExtraspecialBlock.finBlock := by
            change (F.reindex e).blockPerm.range = _
            rw [F.reindex_range_blockPerm]
            exact he
          exact E.extraspecial_rank_five_normalF_packet hG hE hr hExp N hRank hnonab
        · by_cases hTop : Nat.card F.blockPerm.range ≤ 32
          · exact F.small_pair_top_excess_one_normalF_packet hG hsq hTop (by omega) hexcess hOnly N hRank hnonab
          · have hAb := card_abelianization_of_sq_eq_one hG hExp
            rw [hr] at hAb
            have hND := le_commutator_of_excess_one_rank_eq hG hexcess hOnly N hRank
            exact hLarge G F hG (by omega) hr hAb N hND hnonab
    obtain ⟨V,hV,hC,hZ⟩ := hPacket
    exact ⟨V,1,hV,Or.inr (Or.inl ⟨rfl,rfl⟩),by rw [hHalf,one_mul]; exact hC,by rw [hQuarter]; exact hZ⟩
  · obtain ⟨V,hV,hC,hZ⟩ := quotientLogBound_of_hasExcess_two_of_degree_sixteen
      hG inferInstance hexcess N (fun h => hnonab h.is_comm.comm)
    exact ⟨V,5/4,hV,Or.inr (Or.inr ⟨rfl,rfl⟩),by rw [hHalf]; exact hC,by rw [hQuarter]; exact hZ⟩

/-- The coefficient-one and five-quarters Normal-F statements hold for all
actual degree-sixteen excess actions and their literal normal quotients. -/
theorem normalFTarget_degree_sixteen : QuotientLogBoundAtDegree 16 := by
  apply normalFTarget_degree_sixteen_of_large_top
  intro G htrans F hF hG hlarge hrank hAb N hN hND hnonab
  let : IsPretransitive G (Fin 16) := htrans
  let : IsPretransitive F.blockPerm.range (Fin 8) := hF
  let : N.Normal := hN
  exact F.large_top_rank_five_normalF_packet_of_abelianization_card hG hlarge hrank hAb N hND hnonab

/-- info: 'Erdos1162.BinaryNormalF.normalFTarget_degree_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalFTarget_degree_sixteen

end Erdos1162.BinaryNormalF
