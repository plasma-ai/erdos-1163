module

public import Erdos1162.BinaryMiddleNormalBounds
public import Erdos1162.CommutativeKernelRank
public import Erdos1162.ElementarySixteenHeadSix
public import Erdos1162.ElementarySixteenXorChart
public import Erdos1162.TransitiveGeneration

/-!
# Pair kernel dimension in degree thirty-two at rank at least nine

Let `U` be a finite `2`-group acting faithfully on the points of sixteen pairs, preserving the pair
partition and inducing a transitive elementary abelian group on the pairs. If `U` has rank at least
nine, the binary displacement space of the pair kernel has dimension at most eleven
(`finrank_blockKernel_displacement_le_eleven_of_rank_nine`), so the kernel has order at most `2048`.
For any `B` normal in `U` and contained in the pair kernel, `normalGenerationNumber B = 6` gives
`|B| = 2048` (`elementary_normal_kernel_card_eq_2048_of_head_six`).
-/

public section

/-! The binary kernel of a rank-nine degree-thirty-two source with elementary
sixteen-point top has dimension at most eleven in the original pair chart. -/

set_option autoImplicit false
noncomputable section
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open ElementarySixteenMoment

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

private theorem exists_regularSixteen_normalSpace (hcard : Nat.card I = 16) (hU : IsPGroup 2 U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) (B : Subgroup U) [B.Normal] (hBK : B ≤ F.blockKernel) :
    ∃ W : Submodule (ZMod 2) Vector,
      Nonempty ((F.normalSpace B hBK) ≃ₗ[ZMod 2] W) ∧ Stable W ∧
      Nat.card W = 2 ^ normalGenerationNumber B * Nat.card (augmentation W) := by
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g, rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq g)
  let : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  obtain ⟨e, c, hc, he⟩ := elementarySixteen_xor_chart (Classical.choice inferInstance) hcard ht
  let L := elementarySixteenLabelMap e
  let M := F.normalSpace B hBK
  let D := relativeBurnsideDenominator B
  let hDB : D ≤ B := relativeBurnsideDenominator_le B
  let hDK : D ≤ F.blockKernel := hDB.trans hBK
  let W := M.map L.toLinearMap
  have hW : Stable W :=
    elementarySixteenLabelMap_stable e c hc he (F.normalSpace_stable B hBK)
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = augmentation W := by
    change (F.normalSpace (relativeBurnsideDenominator B) hDK).map L.toLinearMap = _
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hBK]
    exact elementarySixteenLabelMap_augmentation e c hc he M
  refine ⟨W, ⟨L.submoduleMap M⟩, hW, ?_⟩
  have hsize := D.relIndex_mul_card B
  change (relativeBurnsideDenominator B).relIndex B * Nat.card (D ⊓ B : Subgroup U) =
    Nat.card B at hsize
  rw [relativeBurnside_relIndex_eq_pow_normalGen hU B, inf_of_le_left hDB] at hsize
  rw [← hAug, ← Nat.card_congr (L.submoduleMap M).toEquiv,
    ← Nat.card_congr (L.submoduleMap (F.normalSpace D hDK)).toEquiv,
    F.card_normalSpace_eq B hBK, F.card_normalSpace_eq D hDK]
  exact hsize.symm

/-- An elementary transitive sixteen-block top and ambient rank at least nine
force the displacement space into the eleven-dimensional second augmentation layer. -/
theorem finrank_blockKernel_displacement_le_eleven_of_rank_nine
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hrank : 9 ≤ Group.rank U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) :
    Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) ≤ 11 := by
  have hpos : 0 < Nat.card I := by omega
  let i := Classical.choice (Nat.card_pos_iff.mp hpos).1
  have htop : Group.rank F.blockPerm.range ≤ 4 := by
    have h := rank_le_natLog_card F.blockPerm.range
    rw [F.card_top_range_of_elementary i hsq, hcard] at h
    exact h
  have hker : Group.rank U ≤ normalGenerationNumber F.blockKernel + Group.rank F.blockPerm.range :=
    rank_le_normalGen_ker_add_rank_range F.blockPerm
  have hhead : 5 ≤ normalGenerationNumber F.blockKernel := by omega
  obtain ⟨W, ⟨L⟩, hW, hsize⟩ :=
    F.exists_regularSixteen_normalSpace hcard hU hsq F.blockKernel le_rfl
  have hAug : 32 * Nat.card (augmentation W) ≤ Nat.card W := by
    rw [hsize]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < 2) hhead)
  rw [L.finrank_eq]
  exact ElementarySixteenHeadSix.finrank_le_eleven_of_head_five W hW hAug

/-- The original pair kernel has at most (2^{11}) elements. -/
theorem rank_nine_elementary_kernel_card_le_2048
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hrank : 9 ≤ Group.rank U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) : Nat.card F.blockKernel ≤ 2048 := by
  let : Fintype I := Fintype.ofFinite I
  rw [← F.card_normalSpace_eq F.blockKernel le_rfl,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (F.finrank_blockKernel_displacement_le_eleven_of_rank_nine hcard hU hrank hsq)

/-- A normal subgroup of head rank six inside the actual elementary-top
pair kernel has exactly eleven binary dimensions. -/
theorem elementary_normal_kernel_card_eq_2048_of_head_six
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) (B : Subgroup U) [B.Normal]
    (hBK : B ≤ F.blockKernel) (hB : normalGenerationNumber B = 6) : Nat.card B = 2048 := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨W, ⟨L⟩, hW, hhead⟩ := F.exists_regularSixteen_normalSpace hcard hU hsq B hBK
  rw [hB] at hhead
  have hdim := ElementarySixteenHeadSix.finrank_eq_eleven_of_head_six W hW hhead
  rw [← F.card_normalSpace_eq B hBK, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod, LinearEquiv.finrank_eq L, hdim]
  decide

end Erdos1162.CyclicBlockCoordinates
