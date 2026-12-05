module

public import Erdos1162.BinaryPairFrameReorientation
import Mathlib.Tactic

/-!
# Split action of a frame with zero-offset lifts

Assembles the permutation with prescribed top `p` and pair offsets `b` (`affinePerm`), which
recovers each element from its block permutation and displacement and determines both
(`affinePerm_injective`). When every top permutation has a zero-offset lift, `affinePerm p b ∈ U`
exactly when `p` lies in the top range and `b` in the kernel flip space
(`affinePerm_mem_iff_of_zeroLiftTop`), so each such pair is realized by an element of `U`
(`exists_with_top_offset_of_zeroLiftTop`).
-/

@[expose] public section

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- The physical permutation with prescribed top and pair offsets. -/
def affinePerm (p : Perm I) (b : I → ZMod 2) : Perm X :=
  F.coordinateEquiv.permCongr ((binaryFibreShift b).trans (p.prodCongr (Equiv.refl (ZMod 2))))

/-- Evaluate the assembled permutation in the original pair coordinates. -/
theorem affinePerm_coordinateEquiv (p : Perm I) (b : I → ZMod 2) (i : I) (x : ZMod 2) :
    F.affinePerm p b (F.coordinateEquiv (i,x)) = F.coordinateEquiv (p i,x + b i) := by
  rw [affinePerm,Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.trans_apply,binaryFibreShift_apply]
  rfl

/-- The original permutation is recovered from its block permutation and displacement. -/
theorem affinePerm_blockPerm_displacement (u : U) :
    F.affinePerm (F.blockPerm u) (F.displacement u) = (u : Perm X) := by
  apply Equiv.ext
  intro y
  obtain ⟨⟨i,x⟩,rfl⟩ := F.coordinateEquiv.surjective y
  rw [F.affinePerm_coordinateEquiv,F.apply_coordinateEquiv]

/-- The top and offset determine the physical permutation, and conversely. -/
theorem affinePerm_injective {p q : Perm I} {b d : I → ZMod 2}
    (h : F.affinePerm p b = F.affinePerm q d) : p=q ∧ b=d := by
  have hp : p=q := by
    apply Equiv.ext
    intro i
    let fibre (j : I) : Set X := Set.range fun x : ZMod 2 => F.coordinateEquiv (j,x)
    have image_fibre (r : Perm I) (c : I → ZMod 2) :
        F.affinePerm r c '' fibre i = fibre (r i) := by
      ext y
      constructor
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact ⟨x + c i,(F.affinePerm_coordinateEquiv r c i x).symm⟩
      · rintro ⟨x,rfl⟩
        refine ⟨F.coordinateEquiv (i,x - c i),⟨_,rfl⟩,?_⟩
        rw [F.affinePerm_coordinateEquiv,sub_add_cancel]
    have hf : fibre (p i) = fibre (q i) := by
      rw [← image_fibre p b,h,image_fibre q d]
    have hm : F.coordinateEquiv (p i,0) ∈ fibre (q i) := hf ▸ ⟨0,rfl⟩
    obtain ⟨x,hx⟩ := hm
    exact (congrArg Prod.fst (F.coordinateEquiv.injective hx)).symm
  subst q
  have hShift : binaryFibreShift b = binaryFibreShift d := by
    have h' := F.coordinateEquiv.permCongr.injective h
    change p.prodCongr (Equiv.refl (ZMod 2)) * binaryFibreShift b =
      p.prodCongr (Equiv.refl (ZMod 2)) * binaryFibreShift d at h'
    exact mul_left_cancel h'
  refine ⟨rfl,?_⟩
  funext i
  simpa only [binaryFibreShift_apply,zero_add] using
    congrArg (fun u : Perm (I × ZMod 2) => (u (i,0)).2) hShift

private theorem offset_inv_eq_zero {u : U} (h : F.displacement u = 0) : F.displacement u⁻¹ = 0 := by
  funext i
  simp only [F.displacement_inv,h,Pi.zero_apply,neg_zero]

/-- With zero-offset lifts for its actual top group, the original action consists
exactly of independent top permutations and actual flip-kernel vectors. -/
theorem affinePerm_mem_iff_of_zeroLiftTop (hzero : F.zeroLiftTop = ⊤) (p : Perm I) (b : I → ZMod 2) :
    F.affinePerm p b ∈ U ↔ p ∈ F.blockPerm.range ∧ b ∈ F.normalSpace F.blockKernel le_rfl := by
  constructor
  · intro h
    let u : U := ⟨F.affinePerm p b,h⟩
    have hu : F.affinePerm (F.blockPerm u) (F.displacement u) = F.affinePerm p b :=
      F.affinePerm_blockPerm_displacement u
    obtain ⟨hp,hb⟩ := F.affinePerm_injective hu
    have hT : F.blockPerm.rangeRestrict u ∈ F.zeroLiftTop := by rw [hzero]; trivial
    obtain ⟨v,hv,hv0⟩ := hT
    have hVu : F.blockPerm v = F.blockPerm u := congrArg Subtype.val hv
    have hk : v⁻¹*u ∈ F.blockKernel := by rw [MonoidHom.mem_ker,map_mul,map_inv,hVu,inv_mul_cancel]
    refine ⟨⟨u,hp⟩,?_⟩
    change ∃ k : F.blockKernel, F.displacement k = b
    refine ⟨⟨v⁻¹*u,hk⟩,?_⟩
    funext i
    change F.displacement (v⁻¹*u) i = b i
    rw [F.displacement_mul,F.offset_inv_eq_zero hv0,hb]
    exact add_zero _
  · rintro ⟨hp,hb⟩
    let t : F.blockPerm.range := ⟨p,hp⟩
    have hT : t ∈ F.zeroLiftTop := by rw [hzero]; trivial
    obtain ⟨v,hv,hv0⟩ := hT
    change ∃ k : F.blockKernel, F.displacement k=b at hb
    obtain ⟨k,hk⟩ := hb
    have he : F.blockPerm (v*k) = p := by
      rw [map_mul,show F.blockPerm k = 1 from k.property,mul_one]
      exact congrArg Subtype.val hv
    have hOffset : F.displacement (v*k) = b := by
      funext i
      rw [F.displacement_mul,hv0]
      have he' : F.displacement k i = b i := congrFun hk i
      exact (add_zero _).trans he'
    rw [← he,← hOffset,F.affinePerm_blockPerm_displacement]
    exact (v*k).property

/-- The literal split action realizes each permitted top and offset pair. -/
theorem exists_with_top_offset_of_zeroLiftTop (hzero : F.zeroLiftTop = ⊤)
    (p : Perm I) (hp : p ∈ F.blockPerm.range) (b : I → ZMod 2)
    (hb : b ∈ F.normalSpace F.blockKernel le_rfl) : ∃ u : U, F.blockPerm u = p ∧ F.displacement u = b := by
  let u : U := ⟨F.affinePerm p b,(F.affinePerm_mem_iff_of_zeroLiftTop hzero p b).mpr ⟨hp,hb⟩⟩
  exact ⟨u,F.affinePerm_injective (F.affinePerm_blockPerm_displacement u)⟩

end Erdos1162.CyclicBlockCoordinates
