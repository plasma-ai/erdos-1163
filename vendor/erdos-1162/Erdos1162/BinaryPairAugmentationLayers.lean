module

public import Erdos1162.BinaryEightPairCoordinates
public import Erdos1162.BinaryKernelDisplacementRank
public import Erdos1162.BinaryPairProducts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Pair-sum and pair-constant layers of augmentations

Pair summation carries the augmentation onto the augmentation of the pair-sum layer
(`pairSumLayer_augmentation`). The constant layer of the augmentation contains both the augmentation
of the constant layer and every product of an inner-kernel vector with a pair-sum vector
(`pairProducts_span_le_constant_augmentation`). For a 2-group with an inner frame on eight blocks,
the layer dimensions give the ambient normal generation number of a subgroup normal in the acting
group and contained in the outer kernel (`normalGen_add_pair_augmentation_finrank`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {I : Type} [Finite I] {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

omit [Finite I] in
private theorem pairSum_shift_aug (t : T) (v : I → ZMod 2) :
    E.pairSum (shift t v) = shift (E.blockPerm.rangeRestrict t) (E.pairSum v) := by
  funext j
  have h := congrFun (E.pairCoordinates_shift t (E.blockPerm t⁻¹) (E.displacement t⁻¹) rfl rfl v) (Fin.natAdd 8 j)
  rw [E.pairCoordinates_right] at h
  simp only [binaryPairAffineRow,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,
    E.pairCoordinates_right,map_inv] at h
  exact h

omit [Finite I] in
private theorem pairConstant_shift_aug (t : T) (v : BinaryEightRows) :
    E.pairConstant (shift (E.blockPerm.rangeRestrict t) v) = shift t (E.pairConstant v) := by
  funext x
  obtain ⟨⟨j,a⟩,rfl⟩ := E.coordinateEquiv.surjective x
  change v ((E.blockPerm t)⁻¹ (E.coordinateEquiv.symm (E.coordinateEquiv (j,a))).1) =
    v (E.coordinateEquiv.symm (t⁻¹.val (E.coordinateEquiv (j,a)))).1
  rw [E.coordinateEquiv.symm_apply_apply, E.apply_coordinateEquiv, E.coordinateEquiv.symm_apply_apply, map_inv]

omit [Finite I] in
/-- Pair summation takes original displacements onto those of the actual pair-sum layer. -/
theorem pairSumLayer_augmentation (W : Submodule (ZMod 2) (I → ZMod 2)) :
    E.pairSumLayer (binaryAugmentation T W) = binaryAugmentation E.blockPerm.range (E.pairSumLayer W) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,v⟩,rfl⟩
    change E.pairSum (shift g v.val + v.val) ∈ binaryAugmentation E.blockPerm.range (E.pairSumLayer W)
    rw [map_add, E.pairSum_shift_aug]
    have hv : E.pairSum v.val ∈ E.pairSumLayer W := Submodule.mem_map.mpr ⟨v.val,v.property,rfl⟩
    exact Submodule.subset_span ⟨(E.blockPerm.rangeRestrict g,⟨E.pairSum v.val,hv⟩),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,v⟩,rfl⟩
    obtain ⟨g,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp v.property
    refine Submodule.mem_map.mpr ⟨shift g w + w, Submodule.subset_span ⟨(g,⟨w,hw⟩),rfl⟩,?_⟩
    rw [map_add, E.pairSum_shift_aug, he]

omit [Finite I] in
/-- Displacements within the constant layer lift to original displacements. -/
theorem augmentation_pairConstantLayer_le (W : Submodule (ZMod 2) (I → ZMod 2)) :
    binaryAugmentation E.blockPerm.range (E.pairConstantLayer W) ≤
      E.pairConstantLayer (binaryAugmentation T W) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,v⟩,rfl⟩
  obtain ⟨g,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
  change E.pairConstant (shift (E.blockPerm.rangeRestrict g) v.val + v.val) ∈ binaryAugmentation T W
  rw [map_add,E.pairConstant_shift_aug]
  exact Submodule.subset_span ⟨(g,⟨E.pairConstant v.val,v.property⟩),rfl⟩

omit [Finite I] in
/-- An original inner-kernel product is in the constant layer of the original displacement space. -/
theorem pair_product_mem_constant_augmentation (W : Submodule (ZMod 2) (I → ZMod 2))
    {a b : BinaryEightRows} (ha : a ∈ E.normalSpace E.blockKernel le_rfl)
    (hb : b ∈ E.pairSumLayer W) : a*b ∈ E.pairConstantLayer (binaryAugmentation T W) := by
  change ∃ k : E.blockKernel, E.displacement k = a at ha
  obtain ⟨k,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hb
  change E.pairConstant (fun i => E.displacement k i * E.pairSum v i) ∈ binaryAugmentation T W
  rw [← E.shift_sub_eq_pair_product k v]
  have he : shift k.val⁻¹ v - v = shift k.val⁻¹ v + v := by
    funext i
    exact CharTwo.sub_eq_add _ _
  rw [he]
  exact Submodule.subset_span ⟨(k.val⁻¹,⟨v,hv⟩),rfl⟩

omit [Finite I] in
theorem pairProducts_span_le_constant_augmentation (W : Submodule (ZMod 2) (I → ZMod 2)) :
    Submodule.span (ZMod 2) (E.pairProducts W) ≤ E.pairConstantLayer (binaryAugmentation T W) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact E.pair_product_mem_constant_augmentation W ha hb

/-- Pair summation and pair-constant vectors account for the dimension of the whole space. -/
theorem finrank_eq_pairSumLayer_add_pairConstantLayer
    {P : Type} (C : CyclicBlockCoordinates T 2 P) (W : Submodule (ZMod 2) (I → ZMod 2)) :
    Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) (C.pairSumLayer W) +
        Module.finrank (ZMod 2) (C.pairConstantLayer W) := by
  let S := C.pairSum.domRestrict W
  let L : C.pairConstantLayer W →ₗ[ZMod 2] S.ker :=
    (C.pairConstant.restrict (q := W) fun _ hx => hx).codRestrict S.ker fun v => by
      apply LinearMap.mem_ker.mpr
      change C.pairSum (C.pairConstant v.val) = 0
      apply LinearMap.mem_ker.mp
      rw [C.pairSum_ker_eq_range_pairConstant]
      exact ⟨v.val, rfl⟩
  have hL : Function.Bijective L := by
    constructor
    · intro v w h
      apply Subtype.ext
      funext j
      have h' : C.pairConstant v.val = C.pairConstant w.val :=
        congrArg (fun x : S.ker => x.val.val) h
      have hj := congrFun h' (C.coordinateEquiv (j, 0))
      change v.val (C.coordinateEquiv.symm (C.coordinateEquiv (j, 0))).1 =
        w.val (C.coordinateEquiv.symm (C.coordinateEquiv (j, 0))).1 at hj
      simpa only [Equiv.symm_apply_apply] using hj
    · intro v
      have hv : v.val.val ∈ C.pairSum.ker := by
        exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp v.property)
      rw [C.pairSum_ker_eq_range_pairConstant] at hv
      obtain ⟨w, hw⟩ := hv
      have hwW : w ∈ C.pairConstantLayer W := by
        change C.pairConstant w ∈ W
        rw [hw]
        exact v.val.property
      exact ⟨⟨w, hwW⟩, Subtype.ext (Subtype.ext hw)⟩
  have hrank := S.finrank_range_add_finrank_ker
  rw [show S.range = C.pairSumLayer W from LinearMap.range_domRestrict _ _,
    ← (LinearEquiv.ofBijective L hL).finrank_eq] at hrank
  exact hrank.symm

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- The exact normal rank leaves the two original displacement dimensions as its complement. -/
theorem normalGen_add_pair_augmentation_finrank (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    let W := F.normalSpace B hB
    let S := E.pairSumLayer W
    let L := E.pairConstantLayer W
    let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
    normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L := by
  dsimp only
  have h := F.normalGen_add_finrank_augmentation hU B hB
  rw [E.finrank_eq_pairSumLayer_add_pairConstantLayer (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)),
    E.pairSumLayer_augmentation, E.finrank_eq_pairSumLayer_add_pairConstantLayer (F.normalSpace B hB)] at h
  simpa only [Nat.add_assoc] using h

end Erdos1162.CyclicBlockCoordinates
