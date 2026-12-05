module

public import Erdos1162.BinaryRegular45TinyFlip
public import Erdos1162.BinaryRegular45TinyGroup
public import Erdos1162.BinaryRegular45TinyLifts

/-!
# Normal-F packet for small denominators over the regular45 inner action

`regular45_augmentation_tiny_normalF_packet` treats a 2-group `U` whose inner top acts on eight
pairs as the translations of the binary three-space, with the even subspaces as the inner and outer
kernel normal spaces. For every normal subgroup `N` of `U` contained in the outer block kernel with
`|N| ≤ 8`, the quotient `U/N` has a normal subgroup `D` satisfying
`commutatorLog D + centralizerLog D ≤ 16` and `centralizerLog D ≤ 8`.
-/

public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration BinaryNormalF

variable {X I : Type} [Finite X] [Fintype I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
  [IsPretransitive E.blockPerm.range (Fin 8)]

/-- An even flip kernel over the regular45 inner action admits a proper-F
construction for the original pair-kernel denominators of order at most eight. -/
theorem regular45_augmentation_tiny_normalF_packet
    (hU : IsPGroup 2 U)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hInner : E.normalSpace E.blockKernel le_rfl = evenSpace (Fin 8))
    (hOuter : F.normalSpace F.blockKernel le_rfl = evenSpace I)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) (hsmall : Nat.card N ≤ 8) :
    ∃ D : Subgroup (U ⧸ N), D.Normal ∧
      commutatorLog D + centralizerLog D ≤ 16 ∧ centralizerLog D ≤ 8 := by
  let M := F.normalSpace N hN
  let A := E.pairConstantLayer M
  have hM := F.normalSpace_stable N hN
  have hA := E.pairConstantLayer_stable hM
  have hdN : Nat.card M = Nat.card N := F.card_normalSpace_eq N hN
  have hMsmall : Nat.card M ≤ 8 := hdN.trans_le hsmall
  have hLower : M ≤ E.pairSum.ker := E.regular45_tiny_le_pairSum_ker hInner M hM hMsmall
  have hMapA : A.map E.pairConstant = M := by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      exact ha
    · intro v hv
      have hh := hLower hv
      rw [E.pairSum_ker_eq_range_pairConstant] at hh
      obtain ⟨a,rfl⟩ := hh
      exact ⟨a,hv,rfl⟩
  have hAcard : Nat.card A = Nat.card N := by
    rw [Nat.card_congr (Submodule.equivMapOfInjective E.pairConstant
      E.pairConstant_injective A).toEquiv, hMapA, hdN]
  obtain ⟨hAeven,s,hseven,hsA,hsdisp⟩ := E.regular45_tiny_even_interval e c hc he A hA
    (hAcard.trans_le hsmall)
  let S := A ⊔ Submodule.span (ZMod 2) {s}
  let V := S.comap E.pairSum
  let W := A.comap E.pairSum
  have hSA : A ≤ S := le_sup_left
  have hSdisp (g : E.blockPerm.range) (w : Fin 8 → ZMod 2) (hw : w ∈ S) : shift g w + w ∈ A := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_add, map_smul, add_add_add_comm, ← smul_add]
    exact A.add_mem (A.add_mem (hA g a ha) ha) (A.smul_mem k (hsdisp g))
  have hSeven : S ≤ evenSpace (Fin 8) :=
    sup_le hAeven (Submodule.span_le.mpr (fun w hw => Set.mem_singleton_iff.mp hw ▸ hseven))
  have hVkernel : V ≤ F.normalSpace F.blockKernel le_rfl := by
    intro v hv
    rw [hOuter,mem_evenSpace,← E.sum_pairSum]
    exact (mem_evenSpace _).mp (hSeven hv)
  have hWV : W ≤ V := Submodule.comap_mono hSA
  have hWkernel := hWV.trans hVkernel
  have hVdisp (t : F.blockPerm.range) (v : I → ZMod 2) (hv : v ∈ V) : shift t v + v ∈ W := by
    change E.pairSum (shift t v + v) ∈ A
    rw [map_add,E.pairSum_shift_regular]
    exact hSdisp _ _ hv
  have hWstable : Stable F.blockPerm.range W := by
    intro t v hv
    change E.pairSum (shift t v) ∈ A
    rw [E.pairSum_shift_regular]
    exact hA _ _ hv
  have hVstable : Stable F.blockPerm.range V := by
    intro t v hv
    have hd := V.add_mem (hWV (hVdisp t v hv)) hv
    have hv0 : v + v = 0 := by
      funext i
      exact CharTwo.add_self_eq_zero _
    rwa [add_assoc,hv0,add_zero] at hd
  let B := F.flipSubgroup V
  let C := F.flipSubgroup W
  let hBK : B ≤ F.blockKernel := F.flipSubgroup_le_ker V
  let hCK : C ≤ F.blockKernel := F.flipSubgroup_le_ker W
  let : B.Normal := F.flipSubgroup_normal V hVstable
  let : C.Normal := F.flipSubgroup_normal W hWstable
  have hBV : F.normalSpace B hBK = V := F.normalSpace_flipSubgroup V hVkernel
  have hCW : F.normalSpace C hCK = W := F.normalSpace_flipSubgroup W hWkernel
  have hNC : N ≤ C := by
    apply F.le_of_normalSpace_le hN hCK
    rw [hCW]
    intro v hv
    change E.pairSum v ∈ A
    rw [show E.pairSum v = 0 from hLower hv]
    exact A.zero_mem
  have hCB : C ≤ B := F.le_of_normalSpace_le hCK hBK (by rw [hCW,hBV]; exact hWV)
  have hBcomm : ⁅B,(⊤ : Subgroup U)⁆ ≤ C := by
    rw [Subgroup.commutator_comm,Subgroup.commutator_le]
    intro u _ b hb
    let k : F.blockKernel := ⟨b,hBK hb⟩
    have hk : F.displacement k ∈ V := (F.mem_flipSubgroup V k).mp hb
    exact F.commutator_mem_of_bits_displacement W u k (hVdisp _ _ hk)
  have hCcard : Nat.card C = Nat.card N * 256 := by
    rw [← F.card_normalSpace_eq C hCK,hCW,E.card_pairSum_preimage A,hAcard]
  obtain ⟨z,hzbits,hzcen,hzder⟩ := E.exists_regular45_derived_constant_flip e c hc he hInner
  obtain ⟨l,hl,hl0⟩ := F.exists_zeroOffset_derived_lift_of_even_kernel z.val hzder
    (fun v hv => hOuter.symm ▸ (mem_evenSpace v).mpr hv)
  have hzdisp (v : I → ZMod 2) :
      shift z.val⁻¹ v + v = E.pairConstant (E.pairSum v) := by
    have hh := E.shift_sub_eq_pair_product z v
    rw [hzbits] at hh
    have hadd : shift z.val⁻¹ v - v = shift z.val⁻¹ v + v := by
      funext j
      exact CharTwo.sub_eq_add _ _
    simpa only [hadd,Pi.one_apply,one_mul] using hh
  have hldisp (u : U) : ⁅l,u⁆ ∈ C := by
    obtain ⟨k,hk,hbits⟩ := F.bits_commutator_zeroOffset_eq_shift_displacement z.val hzcen l hl hl0 u
    have hmem : E.pairConstant (E.pairSum (F.displacement u)) ∈ W := by
      change E.pairSum (E.pairConstant _) ∈ A
      rw [E.pairSum_pairConstant_eq_zero]
      exact A.zero_mem
    have hkC : k.val ∈ C := (F.mem_flipSubgroup W k).mpr (by
      rw [hbits,hzdisp]
      exact hWstable _ _ hmem)
    rw [← commutatorElement_inv,← hk]
    exact C.inv_mem hkC
  apply regular45_tiny_packet_of_normal_lift N B C l hNC hCB hBcomm hldisp hCcard.le
  intro hD
  let D := B ⊔ Subgroup.zpowers l
  let q := QuotientGroup.mk' N
  let QD := D.map q
  let : D.Normal := hD
  let : QD.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective N)
  let Z := Subgroup.centralizer (QD : Set (U ⧸ N))
  let P := Z.comap q
  let : Z.Normal := Subgroup.normal_centralizer
  let : P.Normal := Subgroup.Normal.comap inferInstance q
  have hcomm (u b : U) (hu : u ∈ P) (hb : b ∈ D) : ⁅u,b⁆ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅u,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_centralizer_iff.mp hu (q b) ⟨b,hb,rfl⟩).symm
  let J := P.map F.blockPerm.rangeRestrict
  let : J.Normal := Subgroup.Normal.map inferInstance _ F.blockPerm.rangeRestrict_surjective
  have hVL : E.pairConstant.range ≤ V := by
    rintro _ ⟨a,rfl⟩
    change E.pairSum (E.pairConstant a) ∈ S
    rw [E.pairSum_pairConstant_eq_zero]
    exact S.zero_mem
  have hVs : ∃ v ∈ V, E.pairSum v ∉ A := by
    obtain ⟨v,hv⟩ := E.pairSum_surjective s
    refine ⟨v,?_,hv.symm ▸ hsA⟩
    change E.pairSum v ∈ S
    rw [hv]
    exact (show Submodule.span (ZMod 2) {s} ≤ S from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton s))
  have hJdisp : ∀ t ∈ J, ∀ v ∈ V, shift t v + v ∈ A.map E.pairConstant := by
    intro t ht v hv
    obtain ⟨u,hu,rfl⟩ := ht
    have hv' : v ∈ F.normalSpace B hBK := hBV.symm ▸ hv
    change ∃ b : B, F.displacement b.val = v at hv'
    obtain ⟨b,hb⟩ := hv'
    let k : F.blockKernel := ⟨b.val,hBK b.property⟩
    change F.displacement k = v at hb
    rw [hMapA,← hb]
    exact F.bits_displacement_mem_of_commutator_mem N hN u k
      (hcomm u b.val hu ((show B ≤ D from le_sup_left) b.property))
  have hTop := hU.of_surjective _ F.blockPerm.rangeRestrict_surjective
  have hJ : J = ⊥ := E.regular45_normal_stabilizer_eq_bot hTop J e c he A (hAcard.trans_le hsmall)
    V hVL hVs hJdisp
  have hPK : P ≤ F.blockKernel := by
    intro u hu
    have hh : F.blockPerm.rangeRestrict u ∈ J := ⟨u,hu,rfl⟩
    rw [hJ,Subgroup.mem_bot] at hh
    exact congrArg Subtype.val hh
  have hPC : P ≤ C := by
    intro u hu
    let k : F.blockKernel := ⟨u,hPK hu⟩
    apply (F.mem_flipSubgroup W k).mpr
    have hlD : l ∈ D := (show Subgroup.zpowers l ≤ D from le_sup_right) (Subgroup.mem_zpowers l)
    have hh : ⁅l⁻¹,u⁆ ∈ N := by
      rw [← commutatorElement_inv]
      apply N.inv_mem
      exact hcomm u l⁻¹ hu (D.inv_mem hlD)
    have hd := F.bits_displacement_mem_of_commutator_mem N hN l⁻¹ k hh
    change shift (F.blockPerm.rangeRestrict l⁻¹) (F.displacement k) + F.displacement k ∈ M at hd
    rw [map_inv,show F.blockPerm.rangeRestrict l = z.val from Subtype.ext hl,hzdisp,hMapA.symm] at hd
    obtain ⟨a,ha,heq⟩ := Submodule.mem_map.mp hd
    change E.pairSum (F.displacement k) ∈ A
    have he : a = E.pairSum (F.displacement k) := E.pairConstant_injective heq
    exact he ▸ ha
  have hNleP : N ≤ P := by
    intro u hu
    change q u ∈ Z
    have hqu : q u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
    rw [hqu]
    exact Z.one_mem
  have hsize := q.ker.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk',inf_of_le_left hNleP,
    show P.map q = Z from Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Z] at hsize
  have hZmul := hsize.trans_le ((Subgroup.card_le_of_le hPC).trans_eq hCcard)
  rw [Nat.mul_comm (Nat.card N) 256] at hZmul
  exact Nat.le_of_mul_le_mul_right hZmul Nat.card_pos

end Erdos1162.CyclicBlockCoordinates
