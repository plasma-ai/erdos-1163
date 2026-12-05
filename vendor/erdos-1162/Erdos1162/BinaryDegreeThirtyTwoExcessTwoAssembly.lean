module

public import Erdos1162.BinaryDegreeThirtyTwoUnitNormalF
public import Erdos1162.BinaryRankSixTopQuotientCenter
public import Erdos1162.BinaryRankTenSourceBudget
public import Erdos1162.QuotientCenter
import Erdos1162.BlockKernelNormalGeneration
import Mathlib.Tactic

/-!
# Normal-F target in degree thirty-two

For `e ≥ 0`, the full-subgroup logarithm bounds with coefficient `e` descend from `G/(N ⊓ G')` to
`G/N` (`degreeThirtyTwo_full_top_logs_descend_derived_intersection`).
`degreeThirtyTwo_excess_two_normalF` gives the coefficient `5/4` packet for every nonabelian
quotient of a transitive permutation 2-group of degree 32 with excess two.
`normalFTarget_degree_thirty_two` proves `QuotientLogBoundAtDegree 32`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

private theorem logb_card_le {A B : Type} [Finite A] [Finite B] [Nonempty A]
    (h : Nat.card A ≤ Nat.card B) : Real.logb 2 (Nat.card A : ℝ) ≤ Real.logb 2 (Nat.card B : ℝ) :=
  Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (Nat.card_pos (α := A)))
    (by exact_mod_cast h)

/-- Full-subgroup logarithm bounds descend from the quotient by the intersection
of the original denominator with the derived subgroup. -/
theorem degreeThirtyTwo_full_top_logs_descend_derived_intersection {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {e : ℝ} (he : 0 ≤ e)
    (h : let L := N ⊓ commutator G
      commutatorLog (⊤ : Subgroup (G ⧸ L)) + e*centralizerLog (⊤ : Subgroup (G ⧸ L)) ≤ 16 ∧
        centralizerLog (⊤ : Subgroup (G ⧸ L)) ≤ 8) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) + e*centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 16 ∧
      centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 8 := by
  let L := N ⊓ commutator G
  let q : G ⧸ L →* G ⧸ N := QuotientGroup.lift L (QuotientGroup.mk' N) (by
    rw [QuotientGroup.ker_mk']
    exact inf_le_left)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
    exact ⟨QuotientGroup.mk' L g,rfl⟩
  have hD : Nat.card (commutator (G ⧸ N)) ≤ Nat.card (commutator (G ⧸ L)) := by
    rw [←map_commutator_of_surjective hq]
    exact Nat.le_of_dvd Nat.card_pos ((commutator (G ⧸ L)).card_map_dvd q)
  have hComm : commutatorLog (⊤ : Subgroup (G ⧸ N)) ≤ commutatorLog (⊤ : Subgroup (G ⧸ L)) := by
    simp only [commutatorLog_top]
    exact logb_card_le hD
  have hCent : centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ centralizerLog (⊤ : Subgroup (G ⧸ L)) := by
    simp only [centralizerLog_top]
    exact logb_card_le (card_center_quotient_le_card_center_quotient_inf_commutator N)
  exact ⟨(add_le_add hComm (mul_le_mul_of_nonneg_left hCent he)).trans h.1,hCent.trans h.2⟩

private theorem rank_ten_full_top_logs_of_card_caps {Q : Type} [Group Q] [Finite Q] (d z : ℕ)
    (hD : Nat.card (commutator Q) ≤ 2^d) (hZ : Nat.card (Subgroup.center Q) ≤ 2^z)
    (hBudget : (d : ℝ) + (5/4 : ℝ)*z ≤ 16) (hz8 : z ≤ 8) :
    commutatorLog (⊤ : Subgroup Q) + (5/4 : ℝ)*centralizerLog (⊤ : Subgroup Q) ≤ 16 ∧
      centralizerLog (⊤ : Subgroup Q) ≤ 8 := by
  obtain ⟨hd,hz⟩ := top_logs_le_of_card_bounds hD hZ
  exact ⟨(add_le_add hd (mul_le_mul_of_nonneg_left hz (by norm_num))).trans hBudget,
    hz.trans (by exact_mod_cast hz8)⟩

private theorem rank_ten_nonelementary_derived_top_logs
    (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
    (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hG : IsPGroup 2 G) (hrank : Group.rank G = 10)
    (hNon : ¬ ∀ g : G, (F.blockPerm g)^2 = 1)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hnonab : ¬ ∀ x y : G ⧸ N, x*y=y*x) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) + (5/4 : ℝ)*centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 16 ∧
      centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 8 := by
  let H := F.blockPerm.range
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  let M := N.map beta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let Q := G ⧸ N
  let Z := Subgroup.center Q
  let q := QuotientGroup.mk' N
  let f := binaryRetainedTopMap beta N
  have hf := binaryRetainedTopMap_surjective beta hbeta N
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hker : f.ker = F.blockKernel.map q := (binaryRetainedTopMap_ker beta N).trans (by rw [hbker])
  have hBound (A : Subgroup G) [A.Normal] (hA : A ≤ F.blockKernel) : normalGenerationNumber A ≤ 4 := by
    simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four hG inferInstance hNon hA
  obtain ⟨hKrank,hTopRank⟩ := F.rank_ten_nonelementary_pair_ranks hG hrank hNon
  have hAb := F.rank_ten_nonelementary_source_abelianization_card hG hrank hKrank hTopRank
  have hQAb := (abelianization_card_eq_of_quotient_le_commutator N hN).trans hAb
  obtain ⟨hTotal,_,hTopSmall⟩ := F.rank_ten_nonelementary_source_card_bounds hG hKrank hTopRank
  have hTopQuot : Nat.card (H ⧸ M) ≤ 256 :=
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective M)).trans hTopSmall
  by_cases hKsmall : Nat.card f.ker ≤ 256
  · have hQ : Nat.card Q ≤ 1024*64 := calc
      _ = Nat.card f.ker * Nat.card (H ⧸ M) := (Subgroup.card_ker_mul_card_of_surjective hf).symm
      _ ≤ 256*256 := Nat.mul_le_mul hKsmall hTopQuot
      _ = _ := by norm_num
    have hD := commutator_card_le_of_card_and_abelianization_lower 1024 64 hQAb.ge hQ (by norm_num)
    have hZ := F.quotient_center_card_le_256_of_rank_six_top hG hTopRank N
      (fun h => hnonab h.is_comm.comm)
    exact rank_ten_full_top_logs_of_card_caps 6 8 hD hZ (by norm_num) (by decide)
  have hKLarge : 256 < Nat.card (F.blockKernel.map q) := hker ▸ lt_of_not_ge hKsmall
  have hZlarge := F.quotient_center_card_le_pow_of_large_surviving_kernel hG N hKLarge 4 hBound
  have hOrder := N.card_mul_index
  change Nat.card N * Nat.card Q = Nat.card G at hOrder
  by_cases hBot : N = ⊥
  · have hQ : Nat.card Q ≤ 1024*4096 := by
      rw [hBot,Subgroup.card_bot,one_mul] at hOrder
      exact hOrder.le.trans hTotal
    have hD := commutator_card_le_of_card_and_abelianization_lower 1024 4096 hQAb.ge hQ (by norm_num)
    have hPre := F.center_preimage_le_kernel_of_surviving_kernel_gt_256 hG N hKLarge
    have hZK : Subgroup.center G ≤ F.blockKernel := by
      intro g hg
      apply hPre
      exact Subgroup.map_center_le_center (QuotientGroup.mk'_surjective N) ⟨g,hg,rfl⟩
    have hZZ := F.center_inter_pair_kernel_card_le_two
    rw [inf_eq_left.mpr hZK] at hZZ
    let e : (G ⧸ N) ≃* G := (QuotientGroup.quotientMulEquivOfEq hBot).trans QuotientGroup.quotientBot
    have hZ : Nat.card Z ≤ 2 := (Nat.card_congr (Subgroup.centerCongr e).toEquiv).le.trans hZZ
    exact rank_ten_full_top_logs_of_card_caps 12 1 hD hZ (by norm_num) (by decide)
  · have hQ : Nat.card Q ≤ 1024*2048 := by
      have hN2 : 2 ≤ Nat.card N := N.one_lt_card_iff_ne_bot.mpr hBot
      have h := Nat.mul_le_mul_right (Nat.card Q) hN2
      omega
    have hD := commutator_card_le_of_card_and_abelianization_lower 1024 2048 hQAb.ge hQ (by norm_num)
    exact rank_ten_full_top_logs_of_card_caps 11 4 hD hZlarge (by norm_num) (by decide)

/-- Every original nonabelian quotient of a degree-thirty-two excess-two
binary action admits the coefficient-five-quarters Normal-F packet. -/
theorem degreeThirtyTwo_excess_two_normalF : ExcessTwoQuotientLogBoundAtDegreeThirtyTwo := by
  intro G hG htrans hExcess N hNormal hnonab
  let : IsPretransitive G (Fin 32) := ⟨htrans⟩
  let : N.Normal := hNormal
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨A,hA,hArank⟩ := hExcess.1
  let : A.Normal := hA
  have hA10 : 10 ≤ normalGenerationNumber A := by
    norm_num at hArank
    exact_mod_cast hArank.ge
  have hG10 : 10 ≤ Group.rank G := by
    by_cases hFull : A = ⊤
    · rwa [hFull,normalGenerationNumber_top_eq_rank] at hA10
    · exact ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo G hG (by simp) A hFull (by omega)
  have hRank : Group.rank G = 10 := by
    have hUpper := hExcess.2 ⊤ inferInstance
    rw [normalGenerationNumber_top_eq_rank] at hUpper
    norm_num at hUpper
    exact le_antisymm (by exact_mod_cast hUpper) hG10
  obtain ⟨F,hF⟩ := exists_transitive_binary_frame_fin G hG 16 (by decide) (by simp)
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  by_cases hSq : ∀ g : G, (F.blockPerm g)^2 = 1
  · have hpow (t : F.blockPerm.range) : t^2 = 1 := by
      obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
      exact Subtype.ext (hSq g)
    exact F.elementary_top_normalF32 hG (show 9 ≤ Group.rank G by omega) hpow N hnonab
      (e := 5/4) (by norm_num) le_rfl
  · let L := N ⊓ commutator G
    have hLnonab : ¬ ∀ x y : G ⧸ L, x*y=y*x := by
      intro hc
      apply hnonab
      have hC : commutator G ≤ L := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
        (IsMulCommutative.of_comm hc)
      exact (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (hC.trans inf_le_left)).is_comm.comm
    have hL := rank_ten_nonelementary_derived_top_logs G F hG hRank hSq L inf_le_right hLnonab
    obtain ⟨hC,hZ⟩ := degreeThirtyTwo_full_top_logs_descend_derived_intersection N
      (e := 5/4) (by norm_num) hL
    exact ⟨⊤,inferInstance,hC,hZ⟩

/-- The exact Normal-F target holds at degree thirty-two. -/
theorem normalFTarget_degree_thirty_two : QuotientLogBoundAtDegree 32 :=
  normalFTarget_degree_thirty_two_of_excess_two degreeThirtyTwo_excess_two_normalF

/-- info: 'Erdos1162.BinaryNormalF.degreeThirtyTwo_excess_two_normalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeThirtyTwo_excess_two_normalF

/-- info: 'Erdos1162.BinaryNormalF.normalFTarget_degree_thirty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalFTarget_degree_thirty_two

end Erdos1162.BinaryNormalF
