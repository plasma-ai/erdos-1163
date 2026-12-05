module

public import Erdos1162.BinaryElementaryTopNormalF32
public import Erdos1162.BinaryExtraspecialK14HeadThree
public import Erdos1162.BinaryInnerWidthFourZeroFrame
public import Erdos1162.BinaryRankNineSmallRankSixTopNormalF
import Mathlib.Tactic

/-!
# Source budgets for rank-ten actions with a nonelementary pair top

For a 2-group `U` of rank ten with pair coordinates on sixteen transitive blocks and a nonelementary
top, the pair kernel has exactly four normal generators and the top has rank six
(`rank_ten_nonelementary_pair_ranks`), and then `|Abelianization U| = 1024`
(`rank_ten_nonelementary_source_abelianization_card`). The two width-four inner shapes give
`|U| ≤ 2^22` and a top of order more than `64` and at most `256`
(`rank_ten_nonelementary_source_card_bounds`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF BinaryPermutationGeneration ElementaryEightModule ExtraspecialBinaryModule

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

/-- An ordinary rank-ten source with non-elementary pair top saturates outer
normal rank four and top ordinary rank six. -/
theorem rank_ten_nonelementary_pair_ranks (hU : IsPGroup 2 U) (hrank : Group.rank U = 10)
    (hNon : ¬ ∀ u : U, (F.blockPerm u)^2 = 1) :
    normalGenerationNumber F.blockKernel = 4 ∧ Group.rank F.blockPerm.range = 6 := by
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hH := hU.of_surjective beta hbeta
  let : Group.IsNilpotent U := hU.isNilpotent
  let : Group.IsNilpotent F.blockPerm.range := hH.isNilpotent
  have hK : normalGenerationNumber F.blockKernel ≤ 4 := by
    simpa only [Nat.card_fin] using
      F.normalGenerationNumber_le_card_div_four hU inferInstance hNon (N := F.blockKernel) le_rfl
  have hTop : Group.rank F.blockPerm.range ≤ 6 := by
    rw [←normalGenerationNumber_top_eq_rank]
    simpa only [Nat.card_fin] using
      normalGenerationNumber_le_card_div_four_add_two hH inferInstance (⊤ : Subgroup F.blockPerm.range)
  have hsum : Group.rank U ≤ normalGenerationNumber F.blockKernel + Group.rank F.blockPerm.range := by
    have h := normalGenerationNumber_le_inf_ker_add_map beta hbeta (⊤ : Subgroup U)
    rw [top_inf_eq,show beta.ker = F.blockKernel from F.blockPerm.ker_rangeRestrict,
      Subgroup.map_top_of_surjective beta hbeta,normalGenerationNumber_top_eq_rank,
      normalGenerationNumber_top_eq_rank] at h
    exact h
  omega

/-- The source abelianization has order 1024 because the exact pair kernel
normal rank and the top abelianization attain the rank-ten bound. -/
theorem rank_ten_nonelementary_source_abelianization_card (hU : IsPGroup 2 U)
    (hrank : Group.rank U = 10) (hK : normalGenerationNumber F.blockKernel = 4)
    (hTop : Group.rank F.blockPerm.range = 6) : Nat.card (Abelianization U) = 1024 := by
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hpow (k : beta.ker) : k^2 = 1 := by
    have h : k.val^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hker ▸ k.property⟩)
    exact Subtype.ext h
  have hUpper := card_abelianization_le_of_binary_elementary_kernel beta hbeta hpow
  have hH := degreeSixteen_rank_six_abelianization_card F.blockPerm.range (hU.of_surjective beta hbeta) hTop
  rw [hker,hK,hH] at hUpper
  have hLower := binary_pow_rank_le_card_abelianization hU
  rw [hrank] at hLower
  omega

private theorem k14Basis_matches : (codedSpan [15,51,195]).Nodup ∧
    ∀ w : BitVec 8, inMask k14Masks.1 w = true ↔ w ∈ codedSpan [15,51,195] := by
  decide +kernel

/-- The two actual width-four inner shapes bound the outer source order by
`2^22` and give a nonabelian retained source top of order at most 256. -/
theorem rank_ten_nonelementary_source_card_bounds (hU : IsPGroup 2 U)
    (hK : normalGenerationNumber F.blockKernel = 4) (hTop : Group.rank F.blockPerm.range = 6) :
    Nat.card U ≤ 4194304 ∧ 64 < Nat.card F.blockPerm.range ∧ Nat.card F.blockPerm.range ≤ 256 := by
  let H := F.blockPerm.range
  let W := F.normalSpace F.blockKernel le_rfl
  have hH := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hWide : ¬ Generated H W 3 := by
    intro h
    have h' := F.normalGenerationNumber_le_of_generated (N := F.blockKernel) le_rfl h
    omega
  obtain ⟨E,_,hShapes⟩ := exists_inner_width_four_zero_frame H hH (by simp) hTop.ge W
    (F.normalSpace_stable F.blockKernel le_rfl) hWide
  have hSize := Subgroup.card_ker_mul_card_range F.blockPerm
  change Nat.card F.blockKernel * Nat.card H = Nat.card U at hSize
  have hSizeTop := Subgroup.card_ker_mul_card_range E.blockPerm
  rcases hShapes with ⟨e,c,hc,he,hMask⟩ | ⟨hE,hMask⟩
  · have hi : Function.Injective c := by
      intro g t hgt
      apply Subtype.ext
      apply Equiv.ext
      intro j
      apply e.injective
      change e (g • j) = e (t • j)
      rw [he,he,hgt]
    have hTop8 : Nat.card E.blockPerm.range = 8 := (Nat.card_congr (Equiv.ofBijective c ⟨hi,hc⟩)).trans
      ((Nat.card_congr e).symm.trans (Nat.card_fin 8))
    have hK16 : Nat.card E.blockKernel = 16 := by
      rw [←E.card_normalSpace_eq E.blockKernel le_rfl,
        Nat.card_congr ((elementaryEightLabelMap e).submoduleMap (E.normalSpace E.blockKernel le_rfl)).toEquiv]
      exact (card_mask_matches hMask).symm.trans regular_row27_mask_card
    have hH128 : Nat.card H = 128 := by rw [hTop8,hK16] at hSizeTop; exact hSizeTop.symm
    have hKcap := F.pair_kernel_card_le_32768_of_normal_rank_two (by omega)
    rw [hH128] at hSize
    refine ⟨hSize.symm.le.trans (Nat.mul_le_mul_right 128 hKcap),?_⟩
    change 64 < Nat.card H ∧ Nat.card H ≤ 256
    rw [hH128]
    decide +kernel
  · have hTop32 : Nat.card E.blockPerm.range = 32 := hE.symm ▸ ExtraspecialBlock.card_finBlock
    have hK8 : Nat.card E.blockKernel = 8 := by
      rw [←E.card_normalSpace_eq E.blockKernel le_rfl]
      exact (card_of_codedSpan _ _ k14Basis_matches.1 (fun w => (hMask w).trans (k14Basis_matches.2 w))).trans rfl
    have hH256 : Nat.card H = 256 := by rw [hTop32,hK8] at hSizeTop; exact hSizeTop.symm
    have hDim := F.inner_extraspecial_k14_head_three_layers E hU hE hK8
      F.blockKernel le_rfl (show 3 ≤ normalGenerationNumber F.blockKernel by omega)
    have h13 : Module.finrank (ZMod 2) W ≤ 13 := by
      rcases hDim with hSmall | ⟨_,_,hBig⟩
      · exact hSmall.trans (by decide +kernel)
      · exact hBig.le
    have hKcap : Nat.card F.blockKernel ≤ 8192 := by
      rw [←F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
      exact Nat.pow_le_pow_right (by decide +kernel : 0 < 2) h13
    rw [hH256] at hSize
    refine ⟨hSize.symm.le.trans ((Nat.mul_le_mul_right 256 hKcap).trans (by norm_num)),?_⟩
    change 64 < Nat.card H ∧ Nat.card H ≤ 256
    rw [hH256]
    decide +kernel

end Erdos1162.CyclicBlockCoordinates
