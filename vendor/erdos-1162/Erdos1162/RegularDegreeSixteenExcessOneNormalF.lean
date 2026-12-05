module

public import Erdos1162.DegreeSixteenQuotient
public import Erdos1162.NormalGenerationGapAbelianization
public import Erdos1162.ElementaryEightFullKernel
public import Erdos1162.ElementaryEightQuotientCenter
public import Erdos1162.ElementaryEightRankFiveCapacity
import Erdos1162.BinarySmallOrderStructure
import Erdos1162.DegreeEightOrdinaryRank
import Mathlib.Tactic

/-!
# Excess-one quotients with a regular eight-block top

For a finite group with derived subgroup and center of orders at most `2^d` and `2^z`, where
`d+z ≤ 8` and `z ≤ 4`, some normal `V` satisfies `commutatorLog V + centralizerLog V ≤ 8` and
`centralizerLog V ≤ 4`. For a transitive sixteen-point `2`-group `U` with elementary transitive top
on eight pairs, `regular_rank_five_normalF_packet` gives these bounds in each nonabelian
rank-preserving quotient under rank five and exponent-two abelianization.
`regular_excess_one_normalF_packet` gives them assuming `HasExcess U 16 1` and at most four ambient
normal generators for each proper normal subgroup.
-/

public section

open Equiv MulAction

namespace Erdos1162

/-- Bounds on the derived subgroup and center give the quotient logarithm bounds
with coefficient one, witnessed by the whole group. -/
theorem exists_normal_subgroup_log_bound_of_card_bounds {Q : Type*} [Group Q] [Finite Q]
    {d z : ℕ} (hd : Nat.card (commutator Q) ≤ 2 ^ d)
    (hz : Nat.card (Subgroup.center Q) ≤ 2 ^ z) (hsum : d + z ≤ 8) (hz4 : z ≤ 4) :
    ∃ V : Subgroup Q, V.Normal ∧
      commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  have hg : commutatorLog (⊤ : Subgroup Q) ≤ (d : ℝ) := by
    rw [commutatorLog_le_iff, ← commutator_def]
    exact hd
  have hc : centralizerLog (⊤ : Subgroup Q) ≤ (z : ℝ) := by
    rw [centralizerLog_le_iff, Subgroup.coe_top, Subgroup.centralizer_univ]
    exact hz
  exact ⟨⊤, inferInstance, (add_le_add hg hc).trans (by exact_mod_cast hsum),
    hc.trans (by exact_mod_cast hz4)⟩

namespace CyclicBlockCoordinates

open ElementaryEightModule BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- A regular rank-five sixteen-point source gives the coefficient-one packet
for every nonabelian rank-preserving quotient when its abelianization has exponent two. -/
theorem regular_rank_five_normalF_packet [IsPretransitive U X]
    [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) (hrank : Group.rank U = 5)
    (hexp : ∀ a : Abelianization U, a^2 = 1) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) (hquot : Group.rank (U ⧸ N) = Group.rank U) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨u,rfl⟩ := hf t
    exact Subtype.ext (hsq u)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  let E := elementaryEightLabelMap e
  let B := (F.normalSpace F.blockKernel le_rfl).map E.toLinearMap
  have hB : Stable B := elementaryEightLabelMap_stable e c hc he
    (F.normalSpace_stable F.blockKernel le_rfl)
  have hcardChart (L : Subgroup U) (hL : L ≤ F.blockKernel) :
      Nat.card ((F.normalSpace L hL).map E.toLinearMap) = Nat.card L := by
    exact (Nat.card_congr (E.submoduleMap (F.normalSpace L hL)).toEquiv).symm.trans
      (F.card_normalSpace_eq L hL)
  have hUCard := Subgroup.card_ker_mul_card_range F.blockPerm
  rw [F.card_top_eq_eight_of_elementary hsq,← hcardChart F.blockKernel le_rfl] at hUCard
  change Nat.card B * 8 = Nat.card U at hUCard
  have hcases := regular_kernel_card_cases hB
  by_cases hBsmall : Nat.card B ≤ 16
  · have hdegree : Nat.card X = 16 := by
      rw [← Nat.card_congr F.coordinateEquiv,Nat.card_prod,Nat.card_fin,Nat.card_zmod]
    have hn : ¬ IsMulCommutative (U ⧸ N) := fun h => hnonab h.is_comm.comm
    obtain ⟨V,hV,hd,hz⟩ := exists_commutatorLog_add_mul_centralizerLog_le hdegree hU
      (by omega) hrank.ge N hn (e := 1) (by norm_num)
    exact ⟨V,hV,by simpa only [one_mul] using hd,hz⟩
  have hBmid : Nat.card B = 32 ∨ Nat.card B = 64 ∨ Nat.card B = 128 := by
    rcases hcases.resolve_left hBsmall with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have hr := F.rank_le_four_of_full_regular_eight_kernel e hU hsq h
      omega
  let : IsMulCommutative F.blockPerm.range := IsMulCommutative.of_comm (fun t s =>
    (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_iff_pow_eq_one.mpr (ht g)) t s).eq)
  have hfker : f.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hCommKer : commutator U ≤ F.blockKernel := by
    rw [← hfker]
    exact Abelianization.commutator_subset_ker f
  have hND : N ≤ commutator U := by
    simpa only [QuotientGroup.ker_mk'] using
      ker_le_commutator_of_rank_eq hU
        (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hexp hquot
  have hNker := hND.trans hCommKer
  let L := (F.normalSpace N hNker).map E.toLinearMap
  have hL : Stable L := elementaryEightLabelMap_stable e c hc he
    (F.normalSpace_stable N hNker)
  have hLCard : Nat.card L = Nat.card N := hcardChart N hNker
  let Q := U ⧸ N
  have hCardQ : Nat.card Q ≤ Nat.card U :=
    Nat.card_le_card_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hAbQ : 32 ≤ Nat.card (Abelianization Q) := by
    let : Finite (Abelianization Q) := Finite.of_surjective Abelianization.of
      (QuotientGroup.mk'_surjective (commutator Q))
    have hCard := card_abelianization_sq_ker (hU.to_quotient N)
    rw [hquot,hrank] at hCard
    exact hCard.symm.trans_le (Subgroup.card_le_card_group _)
  have hD_bound (m : ℕ) (hm : Nat.card Q ≤ 32*m) : Nat.card (commutator Q) ≤ m := by
    have hprod := (commutator Q).card_eq_card_quotient_mul_card_subgroup
    change Nat.card Q = Nat.card (Abelianization Q) * Nat.card (commutator Q) at hprod
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32 by decide)
    exact ((Nat.mul_le_mul_right (Nat.card (commutator Q)) hAbQ).trans_eq hprod.symm).trans hm
  by_cases hLarge : Nat.card B ≤ 8 * Nat.card L
  · have hq : Nat.card Q ≤ 64 := by
      have hprod := N.card_eq_card_quotient_mul_card_subgroup
      change Nat.card U = Nat.card Q * Nat.card N at hprod
      rw [hLCard] at hLarge
      apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := N))
      rw [← hprod,← hUCard]
      exact (Nat.mul_le_mul_right 8 hLarge).trans_eq (by omega)
    have hn : ¬ IsMulCommutative Q := fun h => hnonab h.is_comm.comm
    have hz : Nat.card (Subgroup.center Q) ≤ 16 := by
      have hidx := four_le_index_center_of_not_isMulCommutative hn
      have hz4 := Nat.mul_le_mul_right (Nat.card (Subgroup.center Q)) hidx
      rw [(Subgroup.center Q).index_mul_card] at hz4
      omega
    exact exists_normal_subgroup_log_bound_of_card_bounds (d := 1) (z := 4)
      (hD_bound 2 hq) hz (by decide) (by decide)
  · have hCenter := F.elementaryEight_quotient_center_card_mul_le e c hc he N hNker
    change Nat.card (Subgroup.center Q) * Nat.card L ≤
      Nat.card (centerActors B L) * Nat.card (centerFixed B L) at hCenter
    have hCap := regular_rank_five_center_capacity hB hL hBmid (lt_of_not_ge hLarge)
    let : Finite Word := Finite.of_injective BitVec.toFin (fun _ _ h =>
      BitVec.eq_of_toNat_eq (congrArg Fin.val h))
    let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
    have hz := Nat.le_of_mul_le_mul_right (hCenter.trans hCap) (Nat.card_pos (α := L))
    by_cases hJ : Nat.card B = 128
    · rw [ite_eq_left hJ] at hz
      have hq : Nat.card Q ≤ 1024 := hCardQ.trans (by omega)
      exact exists_normal_subgroup_log_bound_of_card_bounds (d := 5) (z := 3)
        (hD_bound 32 hq) hz (by decide) (by decide)
    · rw [ite_eq_right hJ] at hz
      have hq : Nat.card Q ≤ 512 := hCardQ.trans (by rcases hBmid with h | h | h <;> omega)
      exact exists_normal_subgroup_log_bound_of_card_bounds (d := 4) (z := 4)
        (hD_bound 16 hq) hz (by decide) (by decide)

/-- The only-whole excess-one classification supplies the rank and exponent
hypotheses for the actual rank-preserving quotient. -/
theorem regular_excess_one_normalF_packet [IsPretransitive U X]
    [IsPretransitive F.blockPerm.range (Fin 8)] (hU : IsPGroup 2 U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) (hexcess : HasExcess U 16 1)
    (honly : ∀ N : Subgroup U, N.Normal → (16 : ℝ)/4 < normalGenerationNumber N → N = ⊤)
    (N : Subgroup U) [N.Normal] (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x)
    (hquot : Group.rank (U ⧸ N) = Group.rank U) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let : Group.IsNilpotent U := hU.isNilpotent
  obtain ⟨W,hW,hprice⟩ := hexcess.1
  have hbig : (16 : ℝ)/4 < normalGenerationNumber W := by rw [hprice]; norm_num
  rw [honly W hW hbig,normalGenerationNumber_top_eq_rank] at hprice
  norm_num at hprice
  have hrank : Group.rank U = 5 := by exact_mod_cast hprice
  exact F.regular_rank_five_normalF_packet hU hsq hrank
    (abelianization_sq_eq_one_of_excess_one hU hexcess honly) N hnonab hquot

/-- info: 'Erdos1162.CyclicBlockCoordinates.regular_excess_one_normalF_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_excess_one_normalF_packet

end CyclicBlockCoordinates

end Erdos1162
