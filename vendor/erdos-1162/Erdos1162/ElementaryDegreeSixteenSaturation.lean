module

public import Erdos1162.ElementaryEightAugmentationChart
public import Erdos1162.ElementaryEightSaturation
public import Erdos1162.ElementaryDegreeSixteenProfiles
import Mathlib.Tactic

/-!
# Flip kernel saturation in degree sixteen

Let `U` be a permutation `2`-group on eight pairs with transitive elementary abelian top and pair
kernel `K`, and let `N` be normal in `U` with `normalGenerationNumber N ≥ 5`. If the top image of
`N` is proper, then `K ≤ N`, `N` has index two, `normalGenerationNumber K = 3`, and
`relativeBurnsideDenominator K = relativeBurnsideDenominator N ⊓ K`
(`elementary_top_kernel_le_of_rank_five_proper_image`). For the same `N`, these conclusions also
follow if `N` is proper and `rank U ≤ 5` (`elementary_top_kernel_le_of_proper_rank_five`).
-/

@[expose] public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

open BinaryPermutationGeneration

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

/-- The rank-five saturation over a proper actual regular top image forces the
entire flip kernel into the actual normal subgroup. -/
theorem elementary_top_kernel_le_of_rank_five_proper_image
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    F.blockKernel ≤ N ∧ N.index = 2 ∧ normalGenerationNumber F.blockKernel = 3 ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator N ⊓ F.blockKernel := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  let K := F.blockKernel
  let B := N ⊓ K
  let P := N.map f
  let D := relativeBurnsideDenominator B
  let : P.Normal := Subgroup.Normal.map inferInstance _ hf
  let : B.Normal := inferInstanceAs ((N ⊓ F.blockKernel).Normal)
  let hBK : B ≤ K := inf_le_right
  let hDK : D ≤ K := (relativeBurnsideDenominator_le B).trans hBK
  obtain ⟨hB,hP,hPidx⟩ := F.elementary_top_rank_five_saturates_of_proper_image
    ElementaryEightModule.regular_three_seeds hU hsq N hproper hfive
  have hB' : normalGenerationNumber (N ⊓ f.ker) ≤ 3 := by rw [hk]; exact hB.le
  obtain ⟨_,_,hDen,hcomm⟩ := relativeBurnside_saturation_of_intersection_image f hf hU N 3 2 hfive hB' hP.le
  rw [hk] at hDen hcomm
  change ⁅K,N⁆ ≤ D at hcomm
  have hcomm' : ⁅N,K⁆ ≤ D := Subgroup.commutator_comm N K ▸ hcomm
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g,rfl⟩ := hf t
    exact Subtype.ext (hsq g)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  have hci : Function.Injective c := by
    intro g h hgh
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply e.injective
    change e (g • i) = e (h • i)
    rw [he,he,hgh]
  let L := elementaryEightLabelMap e
  let M := F.normalSpace B hBK
  let W := M.map L.toLinearMap
  let E := F.normalSpace K le_rfl
  let V := E.map L.toLinearMap
  have hW : ElementaryEightModule.Stable W :=
    elementaryEightLabelMap_stable e c hc he (F.normalSpace_stable B hBK)
  have hV : ElementaryEightModule.Stable V :=
    elementaryEightLabelMap_stable e c hc he (F.normalSpace_stable K le_rfl)
  have hWV : W ≤ V := Submodule.map_mono (F.normalSpace_mono hBK le_rfl hBK)
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = ElementaryEightModule.augmentation W := by
    change (F.normalSpace (relativeBurnsideDenominator B) hDK).map L.toLinearMap = _
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hBK]
    exact elementaryEightLabelMap_augmentation e c hc he M
  have hHead : Nat.card W = 8*Nat.card (ElementaryEightModule.augmentation W) := by
    have hIdx := relativeBurnside_relIndex_eq_pow_normalGen hU B
    rw [show normalGenerationNumber B = 3 from hB] at hIdx
    change D.relIndex B = 8 at hIdx
    have hSize := D.relIndex_mul_card B
    rw [hIdx,inf_of_le_left (relativeBurnsideDenominator_le B)] at hSize
    rw [← hAug, ← Nat.card_congr (L.submoduleMap M).toEquiv,
      ← Nat.card_congr (L.submoduleMap (F.normalSpace D hDK)).toEquiv,
      F.card_normalSpace_eq B hBK,F.card_normalSpace_eq D hDK]
    exact hSize.symm
  let a : P → BitVec 3 := fun t => c (t.val⁻¹)
  have hai : Function.Injective a := by
    intro g h hgh
    apply Subtype.ext
    exact inv_injective (hci hgh)
  have hFour : 4 ≤ Nat.card (Set.range a) := by
    rw [Nat.card_range_of_injective hai]
    have hSize := P.index_mul_card
    rw [show P.index = 2 from hPidx,F.card_top_eq_eight_of_elementary hsq] at hSize
    omega
  have hAct (b : BitVec 3) (hb : b ∈ Set.range a) (v : BitVec 3 → ZMod 2) (hv : v ∈ V) :
      (fun i => v (b ^^^ i) + v i) ∈ ElementaryEightModule.augmentation W := by
    obtain ⟨t,rfl⟩ := hb
    obtain ⟨u,hu,htu⟩ := t.property
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    change ∃ k : K, F.displacement k = w at hw
    obtain ⟨k,rfl⟩ := hw
    let d : D := ⟨⁅u,k.val⁆,hcomm' (Subgroup.commutator_mem_commutator hu k.property)⟩
    let dk : K := ⟨d.val,hDK d.property⟩
    have dk_eq : dk = MulAut.conjNormal u k*k⁻¹ := by
      apply Subtype.ext
      rfl
    have hm : F.displacement dk ∈ F.normalSpace D hDK := ⟨d,rfl⟩
    rw [← hAug]
    refine Submodule.mem_map.mpr ⟨F.displacement dk,hm,?_⟩
    change L (F.displacement dk) = fun i => L (F.displacement k) (a t ^^^ i) + L (F.displacement k) i
    rw [dk_eq,F.bits_commutator_eq_top_difference,map_add,elementaryEightLabelMap_shift e c he]
    change f u = t.val at htu
    change (fun i => L (F.displacement k) (c (f u)⁻¹ ^^^ i)) + L (F.displacement k) = _
    rw [htu]
    rfl
  have hEq := ElementaryEightModule.regular_saturation hW hV hWV hHead (Set.range a) hFour hAct
  have hEV : E ≤ M := by
    exact (Submodule.map_le_map_iff_of_injective L.injective E M).mp hEq.ge
  have hKB := F.le_of_normalSpace_le le_rfl hBK hEV
  have hKN : K ≤ N := hKB.trans inf_le_left
  have hNindex : N.index = 2 := by
    rw [← N.index_map_eq hf (hk.symm ▸ hKN)]
    exact hPidx
  change normalGenerationNumber B = 3 at hB
  change relativeBurnsideDenominator B = relativeBurnsideDenominator N ⊓ B at hDen
  rw [show B = K from inf_of_le_right hKN] at hB hDen
  exact ⟨hKN,hNindex,hB,hDen⟩

/-- In a source of rank at most five, a proper normal of rank five has proper
actual top image and hence contains the whole flip kernel. -/
theorem elementary_top_kernel_le_of_proper_rank_five
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    F.blockKernel ≤ N ∧ N.index = 2 ∧ normalGenerationNumber F.blockKernel = 3 ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator N ⊓ F.blockKernel := by
  have hnot : N.map F.blockPerm.rangeRestrict ≠ ⊤ := by
    intro hfull
    let : Group.IsNilpotent U := hU.isNilpotent
    have h := F.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hproper
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  exact F.elementary_top_kernel_le_of_rank_five_proper_image hU hsq N hnot hfive

end CyclicBlockCoordinates

end Erdos1162
