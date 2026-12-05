module

public import Erdos1162.BinaryKernelAugmentation
public import Erdos1162.ElementaryEightAugmentation
import Mathlib.Tactic

/-!
# Regular chart for the eight-label augmentation

Given labels `e : I ≃ BitVec 3` on which a group `K` acts by XOR translations `c g`, the linear
isomorphism `elementaryEightLabelMap` from `I → ℤ/2` to `BitVec 3 → ℤ/2` turns pullback by `g` into
XOR translation (`elementaryEightLabelMap_shift`). When `c` is onto, it also carries stable
submodules to stable submodules (`elementaryEightLabelMap_stable`) and the augmentation for `K` to
the augmentation of the XOR action (`elementaryEightLabelMap_augmentation`).
-/

@[expose] public section

namespace Erdos1162

open BinaryPermutationGeneration

section Chart

variable {K I : Type} [Group K] [MulAction K I]
  (e : I ≃ BitVec 3) (c : K → BitVec 3)

/-- Change from the original function coordinates to the eight regular labels. -/
abbrev elementaryEightLabelMap : (I → ZMod 2) ≃ₗ[ZMod 2] (BitVec 3 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm

/-- Pullback by an actual top permutation is XOR translation in the regular chart. -/
theorem elementaryEightLabelMap_shift (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (g : K) (v : I → ZMod 2) :
    elementaryEightLabelMap e (shift g v) = fun i => elementaryEightLabelMap e v (c g⁻¹ ^^^ i) := by
  funext i
  change v (g⁻¹ • e.symm i) = v (e.symm (c g⁻¹ ^^^ i))
  apply congrArg v
  apply e.injective
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- The stable module remains stable in the regular chart. -/
theorem elementaryEightLabelMap_stable (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable K M) :
    ElementaryEightModule.Stable (M.map (elementaryEightLabelMap e).toLinearMap) := by
  intro b v hv
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨g,hg⟩ := hc b
  refine Submodule.mem_map.mpr ⟨shift g⁻¹ u,hM _ _ hu,?_⟩
  change elementaryEightLabelMap e (shift g⁻¹ u) = fun i => elementaryEightLabelMap e u (b ^^^ i)
  rw [elementaryEightLabelMap_shift e c he,inv_inv,hg]

/-- Relabeling carries the augmentation for the actual top to the augmentation of
its XOR action on the regular labels. -/
theorem elementaryEightLabelMap_augmentation (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) :
    (binaryAugmentation K M).map (elementaryEightLabelMap e).toLinearMap =
      ElementaryEightModule.augmentation (M.map (elementaryEightLabelMap e).toLinearMap) := by
  let L := elementaryEightLabelMap e
  let W := M.map L.toLinearMap
  rw [binaryAugmentation,Submodule.map_span,ElementaryEightModule.augmentation]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨⟨g,v⟩,rfl⟩,rfl⟩
    let Lv : W := ⟨L v.val,Submodule.mem_map.mpr ⟨v.val,v.property,rfl⟩⟩
    refine ⟨⟨c g⁻¹,Lv⟩,?_⟩
    change (fun i => L v.val (c g⁻¹ ^^^ i) + L v.val i) = L (shift g v.val + v.val)
    rw [map_add,elementaryEightLabelMap_shift e c he]
    rfl
  · rintro ⟨⟨b,v⟩,rfl⟩
    obtain ⟨u,hu,huv⟩ := Submodule.mem_map.mp v.property
    obtain ⟨g,hg⟩ := hc b
    refine ⟨shift g⁻¹ u + u,⟨⟨g⁻¹,⟨u,hu⟩⟩,rfl⟩,?_⟩
    change L (shift g⁻¹ u + u) = fun i => v.val (b ^^^ i) + v.val i
    change L u = v.val at huv
    rw [map_add,elementaryEightLabelMap_shift e c he,inv_inv,hg,huv]
    rfl

end Chart

end Erdos1162
