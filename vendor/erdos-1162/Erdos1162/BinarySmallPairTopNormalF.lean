module

public import Erdos1162.NormalGenerationGapAbelianization
public import Erdos1162.BinaryLargeSectionCenter
public import Erdos1162.BlockKernelSections
public import Erdos1162.BinarySmallTopCenterBounds
public import Erdos1162.ElementaryEightFullKernel
public import Erdos1162.QuotientLogarithmBounds
import Erdos1162.DegreeEightOrdinaryRank
import Mathlib.Tactic

/-!
# Normal-F packets over a small nonelementary pair top

Treats a 2-group `U` with cyclic block coordinates on eight pairs whose block group is transitive,
of order at most 32 and rank at most three, and not of exponent two. In a noncommutative quotient
`U ⧸ N`, `small_pair_top_rank_five_normalF_packet` finds a normal subgroup `V` with
`commutatorLog V + centralizerLog V ≤ 8` and `centralizerLog V ≤ 4` when `U` and `U ⧸ N` have rank
five and `U` has elementary abelianization. `small_pair_top_excess_one_normalF_packet` finds such a
`V` when instead `U ⧸ N` has the rank of `U`, `HasExcess U 16 1` holds and no normal subgroup other
than `U` needs more than four normal generators.
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

private theorem abelianization_map_surjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) : Function.Surjective (Abelianization.map f) := by
  intro b
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (commutator B) b
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨Abelianization.of x,Abelianization.map_of _ _⟩

private theorem abelianization_square_one_of_surjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (h : ∀ a : Abelianization A, a^2 = 1) :
    ∀ a : Abelianization B, a^2 = 1 := by
  intro a
  obtain ⟨x,rfl⟩ := abelianization_map_surjective f hf a
  rw [← map_pow,h,map_one]

private theorem kernel_card_le_128_of_rank_five [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U)
    (htoprank : Group.rank F.blockPerm.range ≤ 3) : Nat.card F.blockKernel ≤ 128 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  let : Group.IsNilpotent F.blockPerm.range := (hU.of_surjective f hf).isNilpotent
  have hn : F.normalSpace F.blockKernel le_rfl ≠ ⊤ := by
    intro hfull
    have hK := F.normalGen_le_one_of_full_eight_kernel hfull
    have hsum := normalGenerationNumber_le_inf_ker_add_map f hf (⊤ : Subgroup U)
    rw [normalGenerationNumber_top_eq_rank,top_inf_eq,F.blockPerm.ker_rangeRestrict,
      Subgroup.map_top_of_surjective f hf,normalGenerationNumber_top_eq_rank] at hsum
    change Group.rank U ≤ normalGenerationNumber F.blockKernel + Group.rank F.blockPerm.range at hsum
    omega
  have hdim := Submodule.finrank_lt hn
  rw [show Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 by simp] at hdim
  rw [← F.card_normalSpace_eq F.blockKernel le_rfl,
    Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : Module.finrank (ZMod 2)
    (F.normalSpace F.blockKernel le_rfl) ≤ 7)

private theorem unit_packet_of_card_bounds {Q : Type*} [Group Q] [Finite Q] {d z : ℕ}
    (hD : Nat.card (commutator Q) ≤ 2^d) (hZ : Nat.card (Subgroup.center Q) ≤ 2^z)
    (hBudget : d+z ≤ 8) (hz : z ≤ 4) :
    ∃ V : Subgroup Q, V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  have hprod : Nat.card (commutator Q) * Nat.card (Subgroup.center Q) ≤ 2^8 := by
    calc
      _ ≤ 2^d * 2^z := Nat.mul_le_mul hD hZ
      _ = 2^(d+z) := (pow_add ..).symm
      _ ≤ 2^8 := Nat.pow_le_pow_right (by decide) hBudget
  have hcenter := hZ.trans (Nat.pow_le_pow_right (by decide) hz)
  have h := commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 8) (c := 4) hprod hcenter
  exact ⟨⊤,inferInstance,by simpa only [Nat.cast_ofNat] using h⟩

/-- For a nonelementary small pair top, a rank-five quotient of the same
source meets the coefficient-one Normal-F bounds. -/
theorem small_pair_top_rank_five_normalF_packet [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hnon : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (htop : Nat.card F.blockPerm.range ≤ 32) (htoprank : Group.rank F.blockPerm.range ≤ 3)
    (hrank : Group.rank U = 5) (hexp : ∀ a : Abelianization U, a^2 = 1)
    (N : Subgroup U) [N.Normal] (hQrank : Group.rank (U ⧸ N) = 5)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let Q := U ⧸ N
  let q := QuotientGroup.mk' N
  let R := U ⧸ (F.blockKernel ⊔ N)
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hTop := hU.of_surjective f hf
  have hQ := hU.to_quotient N
  have hR := hU.to_quotient (F.blockKernel ⊔ N)
  have hQAb : Nat.card (Abelianization Q) = 32 := by
    rw [card_abelianization_of_sq_eq_one hQ
      (abelianization_square_one_of_surjective q (QuotientGroup.mk'_surjective N) hexp),hQrank]
    decide
  have hTopAb : Nat.card (Abelianization F.blockPerm.range) ≤ 8 := by
    rw [card_abelianization_of_sq_eq_one hTop (abelianization_square_one_of_surjective f hf hexp)]
    exact Nat.pow_le_pow_right (by decide) htoprank
  have hRcard : Nat.card R ≤ 32 := (Nat.card_le_card_of_surjective _ (F.blockSectionMap_surjective N)).trans htop
  let : Finite (Abelianization F.blockPerm.range) := Finite.of_surjective Abelianization.of
    (QuotientGroup.mk'_surjective (commutator F.blockPerm.range))
  have hRAb : Nat.card (Abelianization R) ≤ 8 := (Nat.card_le_card_of_surjective _
    (abelianization_map_surjective _ (F.blockSectionMap_surjective N))).trans hTopAb
  have hQnon : ¬ IsMulCommutative Q := fun h => hnonab h.is_comm.comm
  have hsize : Nat.card Q = N.relIndex F.blockKernel * Nat.card R := by
    change N.index = N.relIndex F.blockKernel * (F.blockKernel ⊔ N).index
    rw [F.index_eq_relIndex_blockKernel_mul N, Subgroup.inf_relIndex_right]
  have hnon' : ∃ u : U, F.blockPerm u * F.blockPerm u ≠ 1 := by
    simpa only [pow_two, not_forall] using hnon
  have hcenter := F.card_center_quotient_le_four_mul_card_center_blockSection N hU hnon'
  have hD_bound (m : ℕ) (hm : Nat.card Q ≤ 32*m) : Nat.card (commutator Q) ≤ m := by
    have hprod := (commutator Q).card_eq_card_quotient_mul_card_subgroup
    change Nat.card Q = Nat.card (Abelianization Q) * Nat.card (commutator Q) at hprod
    rw [hQAb] at hprod
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32 by decide)
    rwa [← hprod]
  by_cases hsmall : N.relIndex F.blockKernel ≤ 16
  · have hq : Nat.card Q ≤ 512 := hsize.trans_le (Nat.mul_le_mul hsmall hRcard)
    have hz : Nat.card (Subgroup.center Q) ≤ 16 := by
      by_cases hRcomm : IsMulCommutative R
      · let : IsMulCommutative R := hRcomm
        have hr8 : Nat.card R ≤ 8 := by
          change Nat.card (R ⧸ commutator R) ≤ 8 at hRAb
          rw [commutator_eq_bot,Nat.card_congr (QuotientGroup.quotientBot (G := R)).toEquiv] at hRAb
          exact hRAb
        exact card_center_le_16_of_card_le_128 hQ
          (hsize.trans_le (Nat.mul_le_mul hsmall hr8)) hQAb hQnon
      · have hRz := card_center_le_4_of_card_le_32 hR hRcard hRAb hRcomm
        exact hcenter.trans (Nat.mul_le_mul_left 4 hRz)
    exact unit_packet_of_card_bounds (d := 4) (z := 4) (hD_bound 16 hq) hz (by decide) (by decide)
  · have hKsize := F.kernel_card_le_128_of_rank_five hU hrank.ge htoprank
    let B := N ⊓ F.blockKernel
    have hK := N.relIndex_mul_card (K := F.blockKernel)
    have hLarge : 16 * Nat.card B < Nat.card F.blockKernel :=
      (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hsmall) Nat.card_pos).trans_eq hK
    have hCK := F.center_preimage_le_kernel_of_large_section hU N hLarge
    by_cases hmedium : N.relIndex F.blockKernel ≤ 64
    · have hq : Nat.card Q ≤ 2048 := hsize.trans_le (Nat.mul_le_mul hmedium hRcard)
      exact unit_packet_of_card_bounds (d := 6) (z := 2)
        (hD_bound 64 hq) (F.card_center_quotient_le_four_of_preimage_le_blockKernel N hU hnon' hCK) (by decide) (by decide)
    · have hNK : N ≤ F.blockKernel := by
        intro u hu
        apply hCK
        change q u ∈ Subgroup.center Q
        rw [show q u = 1 from (QuotientGroup.eq_one_iff _).mpr hu]
        exact Subgroup.one_mem _
      obtain ⟨k,hk⟩ := (hU.to_subgroup F.blockKernel).index (N.subgroupOf F.blockKernel)
      change N.relIndex F.blockKernel = 2^k at hk
      have hkge : 7 ≤ k := by
        by_contra! hn
        have hs := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 6 by omega)
        rw [hk] at hmedium
        exact hmedium hs
      have h128 : 128 ≤ N.relIndex F.blockKernel :=
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hkge).trans_eq hk.symm
      have hSizeB : Nat.card B = 1 := by
        have hc := (Nat.mul_le_mul_right (Nat.card B) h128).trans (hK.trans_le hKsize)
        have hp : 1 ≤ Nat.card B := Nat.card_pos
        omega
      have hNbot : N = ⊥ := by
        change Nat.card (N ⊓ F.blockKernel : Subgroup U) = 1 at hSizeB
        rw [inf_eq_left.mpr hNK] at hSizeB
        exact N.eq_bot_of_card_eq hSizeB
      have hZK : Subgroup.center U ≤ F.blockKernel := by
        intro u hu
        apply hCK
        change q u ∈ Subgroup.center Q
        apply Subgroup.mem_center_iff.mpr
        intro y
        obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N y
        change q v * q u = q u * q v
        simpa only [map_mul] using congrArg q (Subgroup.mem_center_iff.mp hu v)
      let e : Q ≃* U :=
        (QuotientGroup.quotientMulEquivOfEq hNbot).trans QuotientGroup.quotientBot
      have hz := (Nat.card_congr (Subgroup.centerCongr e).toEquiv).trans_le
        (F.card_center_le_two_of_le_blockKernel hZK)
      have hq : Nat.card Q ≤ 4096 := (Nat.card_le_card_of_surjective q
        (QuotientGroup.mk'_surjective N)).trans ((Subgroup.card_ker_mul_card_range F.blockPerm).symm.trans_le
          (Nat.mul_le_mul hKsize htop))
      exact unit_packet_of_card_bounds (d := 7) (z := 1) (hD_bound 128 hq) hz (by decide) (by decide)

/-- The excess-one classification supplies the source rank and abelianization
hypotheses for the actual normal quotient over a small nonelementary top. -/
theorem small_pair_top_excess_one_normalF_packet [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hnon : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (htop : Nat.card F.blockPerm.range ≤ 32) (htoprank : Group.rank F.blockPerm.range ≤ 3)
    (hexcess : HasExcess U 16 1)
    (honly : ∀ N : Subgroup U, N.Normal → (16 : ℝ)/4 < normalGenerationNumber N → N = ⊤)
    (N : Subgroup U) [N.Normal] (hquot : Group.rank (U ⧸ N) = Group.rank U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let : Group.IsNilpotent U := hU.isNilpotent
  obtain ⟨W,hW,hprice⟩ := hexcess.1
  have hbig : (16 : ℝ)/4 < normalGenerationNumber W := by rw [hprice]; norm_num
  rw [honly W hW hbig,normalGenerationNumber_top_eq_rank] at hprice
  norm_num at hprice
  have hRank : Group.rank U = 5 := by exact_mod_cast hprice
  exact F.small_pair_top_rank_five_normalF_packet hU hnon htop htoprank hRank
    (abelianization_sq_eq_one_of_excess_one hU hexcess honly) N (hquot.trans hRank) hnonab

/-- info: 'Erdos1162.CyclicBlockCoordinates.small_pair_top_excess_one_normalF_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_pair_top_excess_one_normalF_packet

end Erdos1162.CyclicBlockCoordinates
