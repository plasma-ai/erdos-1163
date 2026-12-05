module

public import Erdos1162.BinaryInnerWidthFourZeroFrame
public import Erdos1162.BinaryExtraspecialK14Coordinates

/-!
# Common flips and extra shear from rank-six inner models

`exists_common_flip_and_extra_of_inner_width_four` assumes zero-offset lifts for the whole
eight-pair top and either the regular translation model with kernel mask `regularRows 27` or the
extraspecial K14 model. It gives a single numbering of the sixteen outer blocks in which elements of
the original group induce the four bit flips and the shear that flips bit zero when bit three is
set.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction
open AlgebraicNormalForm (translate)
open ElementaryEightModule (decode maskHas regularRows)
open ExtraspecialBinaryModule (inMask k14Masks pinnedToNative pinnedTop
  common_regularTranslation_mem_pinnedTop vector)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem common_coordinate_flip : ∀ (i : Fin 4) (j : Fin 8) (b : ZMod 2),
    binaryCommonCoordinate (binaryCommonTranslationTop i j,b + binaryCommonTranslationOffset i j) =
      translate (binaryCommonCoordinate (j,b)) i := by decide +kernel

private theorem common_coordinate_extra : ∀ (j : Fin 8) (b : ZMod 2),
    binaryCommonCoordinate (j,b + digitVector 8 120 j) =
      (if (binaryCommonCoordinate (j,b)).val.testBit 3 then
        translate (binaryCommonCoordinate (j,b)) 0 else binaryCommonCoordinate (j,b)) := by
  decide +kernel

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
  (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

private def commonLabels (r : Perm (Fin 8)) : I ≃ Fin 16 :=
  (E.coordinateEquiv.symm.trans (r.prodCongr (Equiv.refl (ZMod 2)))).trans binaryCommonCoordinate

/-- Realize one pair-preserving Boolean operation by a lift in the original
group. The offset is drawn from the actual inner flip space. -/
private theorem lift_common_row (r : Perm (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (p : Perm (Fin 8)) (hp : r.symm.permCongr p ∈ E.blockPerm.range)
    (a : Fin 8 → ZMod 2)
    (ha : (fun j => a (r j)) ∈ E.normalSpace E.blockKernel le_rfl)
    (q : Fin 16 → Fin 16)
    (hpoint : ∀ j b,binaryCommonCoordinate (p j,b+a j) = q (binaryCommonCoordinate (j,b))) :
    ∃ u : U,∀ j : Fin 16,
      F.blockPerm u⁻¹ ((commonLabels F E r).symm j) = (commonLabels F E r).symm (q j) := by
  obtain ⟨t,ht,ha'⟩ := E.exists_with_top_offset_of_zeroLiftTop hzero _ hp _ ha
  obtain ⟨u,hu⟩ := F.blockPerm.rangeRestrict_surjective t
  have huv : F.blockPerm u = t.val := congrArg Subtype.val hu
  let e := commonLabels F E r
  have h (x : I) : e (F.blockPerm u x) = q (e x) := by
    obtain ⟨⟨j,b⟩,rfl⟩ := E.coordinateEquiv.surjective x
    rw [huv,E.apply_coordinateEquiv t j b,ht,ha']
    change binaryCommonCoordinate
      (r (E.coordinateEquiv.symm (E.coordinateEquiv (r.symm (p (r j)),b+a (r j)))).1,
        (E.coordinateEquiv.symm (E.coordinateEquiv (r.symm (p (r j)),b+a (r j)))).2) =
      q (binaryCommonCoordinate
        (r (E.coordinateEquiv.symm (E.coordinateEquiv (j,b))).1,(E.coordinateEquiv.symm (E.coordinateEquiv (j,b))).2))
    rw [E.coordinateEquiv.symm_apply_apply,E.coordinateEquiv.symm_apply_apply,r.apply_symm_apply]
    exact hpoint (r j) b
  refine ⟨u⁻¹,?_⟩
  intro j
  change F.blockPerm (u⁻¹)⁻¹ (e.symm j) = e.symm (q j)
  rw [inv_inv]
  apply e.injective
  rw [e.apply_symm_apply,h,e.apply_symm_apply]

private theorem common_flips_and_extra_of_rows (r : Perm (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3,r.symm.permCongr (binaryCommonRegularTranslation i) ∈ E.blockPerm.range)
    (hOne : (1 : Fin 8 → ZMod 2) ∈ E.normalSpace E.blockKernel le_rfl)
    (hExtra : (fun j => digitVector 8 120 (r j)) ∈ E.normalSpace E.blockKernel le_rfl) :
    ∃ e : I ≃ Fin 16,
      (∀ i : Fin 4,∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) ∧
      (∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) =
        e.symm (if j.val.testBit 3 then translate j 0 else j)) := by
  have htop (i : Fin 4) : r.symm.permCongr (binaryCommonTranslationTop i) ∈ E.blockPerm.range := by
    refine Fin.cases ?_ (fun j => hreg j) i
    change r.symm.permCongrHom (1 : Perm (Fin 8)) ∈ E.blockPerm.range
    rw [map_one]
    exact E.blockPerm.range.one_mem
  have hoff (i : Fin 4) :
      (fun j => binaryCommonTranslationOffset i (r j)) ∈ E.normalSpace E.blockKernel le_rfl := by
    exact Fin.cases hOne (fun _ => (E.normalSpace E.blockKernel le_rfl).zero_mem) i
  refine ⟨commonLabels F E r,fun i => F.lift_common_row E r hzero _ (htop i) _ (hoff i) _
    (common_coordinate_flip i),?_⟩
  have htopOne : r.symm.permCongr (1 : Perm (Fin 8)) ∈ E.blockPerm.range := htop 0
  exact F.lift_common_row E r hzero 1 htopOne _ hExtra
    (fun j => if j.val.testBit 3 then translate j 0 else j)
    (fun j b => by simpa only [Equiv.Perm.one_apply] using common_coordinate_extra j b)

/-- The pinned common numbering as three-bit labels for the regular top. -/
private def commonRegularXorLabels : Fin 8 ≃ BitVec 3 where
  toFun := ![(0 : BitVec 3),3,2,5,4,7,6,1]
  invFun w := ![(0 : Fin 8),7,2,1,4,3,6,5] w.toFin
  left_inv := by decide +kernel
  right_inv w := by
    have h : ∀ i : Fin 8,
        ![(0 : BitVec 3),3,2,5,4,7,6,1] (![(0 : Fin 8),7,2,1,4,3,6,5] i) =
          BitVec.ofFin i := by decide +kernel
    exact (h w.toFin).trans (BitVec.ofFin_toFin w)

private theorem regular_xor_step : ∀ (i : Fin 3) (j : Fin 8),
    commonRegularXorLabels (binaryCommonRegularTranslation i j) =
      BitVec.ofNat 3 (2^i.val) ^^^ commonRegularXorLabels j := by decide +kernel

private theorem regular_extra_decode : ∀ j : Fin 8,
    decode 240 (commonRegularXorLabels j) = digitVector 8 120 j := by decide +kernel

private theorem common_flips_and_extra_of_regular (hzero : E.zeroLiftTop = ⊤)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g j,e (g • j) = c g ^^^ e j)
    (hmask : ∀ w,maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    ∃ d : I ≃ Fin 16,
      (∀ i : Fin 4,∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (d.symm j) = d.symm (translate j i)) ∧
      (∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (d.symm j) =
        d.symm (if j.val.testBit 3 then translate j 0 else j)) := by
  let r := e.trans commonRegularXorLabels.symm
  have hr (j : Fin 8) : commonRegularXorLabels (r j) = e j := commonRegularXorLabels.apply_symm_apply _
  have hr' (j : Fin 8) : e (r.symm j) = commonRegularXorLabels j := e.apply_symm_apply _
  have hreg (i : Fin 3) : r.symm.permCongr (binaryCommonRegularTranslation i) ∈ E.blockPerm.range := by
    obtain ⟨g,hg⟩ := hc (BitVec.ofNat 3 (2^i.val))
    obtain ⟨t,ht⟩ := E.blockPerm.rangeRestrict_surjective g
    refine ⟨t,?_⟩
    have htg : E.blockPerm t = g.val := congrArg Subtype.val ht
    rw [htg]
    apply Equiv.ext
    intro j
    apply e.injective
    change e (g • j) = e (r.symm (binaryCommonRegularTranslation i (r j)))
    rw [he,hg,hr',regular_xor_step,hr]
  have hword {w : ElementaryEightModule.Word} (hw : maskHas (regularRows 27).mask w) :
      (fun j => decode w (e j)) ∈ E.normalSpace E.blockKernel le_rfl := by
    obtain ⟨a,ha,hEq⟩ := Submodule.mem_map.mp ((hmask w).mp hw)
    have hf : a = fun j => decode w (e j) := by
      funext j
      have h := congrFun hEq (e j)
      change a (e.symm (e j)) = decode w (e j) at h
      rwa [e.symm_apply_apply] at h
    exact hf ▸ ha
  have hOne : (1 : Fin 8 → ZMod 2) ∈ E.normalSpace E.blockKernel le_rfl := by
    have h := hword (w := 255) (by decide +kernel)
    have hf : (fun j => decode 255 (e j)) = (1 : Fin 8 → ZMod 2) := by
      funext j
      exact (show ∀ b : BitVec 3,decode 255 b = 1 by decide +kernel) (e j)
    rwa [hf] at h
  have hExtra : (fun j => digitVector 8 120 (r j)) ∈ E.normalSpace E.blockKernel le_rfl := by
    have h := hword (w := 240) (by decide +kernel)
    have hf : (fun j => decode 240 (e j)) = fun j => digitVector 8 120 (r j) := by
      funext j
      rw [← hr j]
      exact regular_extra_decode (r j)
    rwa [hf] at h
  exact F.common_flips_and_extra_of_rows E r hzero hreg hOne hExtra

private theorem common_flips_and_extra_of_extraspecial (hzero : E.zeroLiftTop = ⊤)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hmask : ∀ w,vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true) :
    ∃ e : I ≃ Fin 16,
      (∀ i : Fin 4,∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) ∧
      (∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) =
        e.symm (if j.val.testBit 3 then translate j 0 else j)) := by
  let r := pinnedToNative.symm
  have hreg (i : Fin 3) : r.symm.permCongr (binaryCommonRegularTranslation i) ∈ E.blockPerm.range := by
    have h := common_regularTranslation_mem_pinnedTop i
    unfold pinnedTop at h
    obtain ⟨g,hg,hEq⟩ := Subgroup.mem_map.mp h
    have he : pinnedToNative.permCongr (binaryCommonRegularTranslation i) = g := by
      rw [← hEq]
      apply Equiv.ext
      intro j
      change pinnedToNative (pinnedToNative.symm (g (pinnedToNative (pinnedToNative.symm j)))) = g j
      rw [pinnedToNative.apply_symm_apply,pinnedToNative.apply_symm_apply]
    change pinnedToNative.permCongr (binaryCommonRegularTranslation i) ∈ E.blockPerm.range
    rw [he,htop]
    exact hg
  have hOne : (1 : Fin 8 → ZMod 2) ∈ E.normalSpace E.blockKernel le_rfl := by
    rw [show (1 : Fin 8 → ZMod 2) = vector 255 by decide +kernel]
    exact (hmask 255).mpr (by decide +kernel)
  have hExtra : (fun j => digitVector 8 120 (r j)) ∈ E.normalSpace E.blockKernel le_rfl := by
    change (fun j => digitVector 8 120 (pinnedToNative.symm j)) ∈ E.normalSpace E.blockKernel le_rfl
    rw [show (fun j => digitVector 8 120 (pinnedToNative.symm j)) = vector 240 by decide +kernel]
    exact (hmask 240).mpr (by decide +kernel)
  exact F.common_flips_and_extra_of_rows E r hzero hreg hOne hExtra

/-- Both original rank-six inner models provide the four Boolean flips
and the additional shear on the same labelled outer block action. -/
theorem exists_common_flip_and_extra_of_inner_width_four (hzero : E.zeroLiftTop = ⊤)
    (hcases : (∃ (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3),
      Function.Surjective c ∧ (∀ g i,e (g • i) = c g ^^^ e i) ∧
      ∀ w,maskHas (regularRows 27).mask w ↔
        decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) ∨
      (E.blockPerm.range = ExtraspecialBlock.finBlock ∧ ∀ w,
        vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)) :
    ∃ e : I ≃ Fin 16,
      (∀ i : Fin 4,∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) ∧
      (∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) =
        e.symm (if j.val.testBit 3 then translate j 0 else j)) := by
  rcases hcases with ⟨e,c,hc,he,hmask⟩ | ⟨htop,hmask⟩
  · exact F.common_flips_and_extra_of_regular E hzero e c hc he hmask
  · exact F.common_flips_and_extra_of_extraspecial E hzero htop hmask

/-- info: 'Erdos1162.CyclicBlockCoordinates.exists_common_flip_and_extra_of_inner_width_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_common_flip_and_extra_of_inner_width_four

end Erdos1162.CyclicBlockCoordinates
