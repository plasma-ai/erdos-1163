module

public import Erdos1162.BinaryHighTopKernelData
public import Erdos1162.BinaryHighTopProperF

/-!
# Proper Normal-F packet for the specified high top

Suppose an eight-block pair frame for `U` has top census mask
`260215927645423530883757052741940396995` and kernel flip space given by module row `13`. If `N` is
normal in `U` and the flip space of its intersection with the pair kernel is row `0` or `1`, the
quotient `U / N` has a normal subgroup `W` with `commutatorLog W + centralizerLog W ≤ 8` and
`centralizerLog W ≤ 4` (`high_top_properF_packet`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators commutatorElement

namespace Erdos1162.BinaryHighTop

open TreeSylowEight ExtraspecialBinaryModule BinaryPermutationGeneration

private def properFMask : Mask := 260215927645423530883757052741940396995

private def bodyRow (a : Fin 15) : Fin 15 := if a = 0 then 9 else 13

private def costRow (a : Fin 15) : Fin 15 := if a = 0 then 8 else 9

private def fixedKernelCodes (a : Fin 15) : List (BitVec 8) :=
  (codedSpan (moduleBasis 13)).filter fun x => inMask (moduleMask a) (actWord 120 x ^^^ x)

private def actorWords (b a : Fin 15) : List (Fin 128) :=
  (topWords properFMask).filter (wordFixesAxisMod b a)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem properF_check (a : Fin 15) (ha : a = 0 ∨ a = 1) :
    let b := bodyRow a
    let c := costRow a
    moduleMask b ||| moduleMask 13 = moduleMask 13 ∧
    moduleMask c ||| moduleMask 13 = moduleMask 13 ∧
    moduleMask a ||| moduleMask c = moduleMask c ∧
    ((topWords properFMask).all fun w => (moduleBasis c).all fun x =>
      inMask (moduleMask c) (actWord w x)) = true ∧
    ((List.finRange 256).all fun x => inMask (moduleMask c)
      (actWord 120 (BitVec.ofFin x) ^^^ BitVec.ofFin x)) = true ∧
    ((topWords properFMask).all fun w => (moduleBasis b).all fun x =>
      inMask (moduleMask c) (actWord w x ^^^ x)) = true ∧
    axisCodeCount c ≤ axisCodeCount a * 16 ∧
    (fixedKernelCodes a).length * (actorWords b a).length ≤ axisCodeCount a * 16 := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem even_kernel_check (x : Fin 256) :
    (∑ i : Fin 8, vector (BitVec.ofFin x) i) = 0 →
    inMask (moduleMask 13) (BitVec.ofFin x) = true := by
  revert x
  decide +kernel

private theorem mem_G_iff {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask) (w : Fin 128) :
    (⟨w⟩ : Element) ∈ G ↔ properFMask.getLsbD w.val = true := by
  rw [← IndexTwoCensus.mem_members, hm, mem_maskRow]
  rfl

private theorem word_mem_topWords {G : Subgroup Element} (hm : IndexTwoCensus.members G =
    maskRow properFMask) (w : Fin 128) (hw : (⟨w⟩ : Element) ∈ G) :
    w ∈ topWords properFMask :=
  List.mem_filter.mpr ⟨List.mem_finRange _, (mem_G_iff hm w).mp hw⟩

private def centralTop {G : Subgroup Element} (hm : IndexTwoCensus.members G = maskRow properFMask) :
    G.map elementPermutation :=
  ⟨elementPermutation ⟨120⟩, ⟨⟨120⟩, (mem_G_iff hm _).mpr (by decide +kernel), rfl⟩⟩

private theorem central_check (w : Fin 128) :
    properFMask.getLsbD w.val = true → product w 120 = product 120 w := by
  revert w
  decide +kernel

private theorem centralTop_mem_center {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask) :
    centralTop hm ∈ Subgroup.center (G.map elementPermutation) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨⟨w⟩, hw, hg⟩ := g.property
  apply Subtype.ext
  change g.val * elementPermutation ⟨120⟩ = elementPermutation ⟨120⟩ * g.val
  rw [← hg, ←map_mul, ←map_mul]
  exact congrArg (fun x : Fin 128 => elementPermutation ⟨x⟩) (central_check w ((mem_G_iff hm w).mp hw))

private theorem centralTop_mem_derived {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask) :
    centralTop hm ∈ commutator (G.map elementPermutation) := by
  let x : G.map elementPermutation := ⟨elementPermutation ⟨30⟩,
    ⟨⟨30⟩, (mem_G_iff hm _).mpr (by decide +kernel), rfl⟩⟩
  let y : G.map elementPermutation := ⟨elementPermutation ⟨48⟩,
    ⟨⟨48⟩, (mem_G_iff hm _).mpr (by decide +kernel), rfl⟩⟩
  have he : ⁅x,y⁆ = centralTop hm := by
    apply Subtype.ext
    change ⁅elementPermutation ⟨30⟩, elementPermutation ⟨48⟩⁆ = elementPermutation ⟨120⟩
    rw [← map_commutatorElement]
    exact congrArg elementPermutation
      (show ⁅(⟨30⟩ : Element), (⟨48⟩ : Element)⁆ = ⟨120⟩ by decide +kernel)
  rw [← he]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

private theorem vector_top_shift {G : Subgroup Element} {g : G.map elementPermutation}
    {w : Fin 128} (hg : g.val = elementPermutation ⟨w⟩) (v : BitVec 8) :
    vector (actWord w v) = shift g⁻¹ (vector v) := by
  funext i
  rw [vector_actWord, shift_apply, inv_inv]
  change vector v (action (word w) i) = vector v (g.val i)
  rw [hg, elementPermutation_apply, action_word_eq_bitAction]

private theorem vector_top_difference {G : Subgroup Element} {g : G.map elementPermutation}
    {w : Fin 128} (hg : g.val = elementPermutation ⟨w⟩) (v : BitVec 8) :
    vector (actWord w v ^^^ v) = shift g⁻¹ (vector v) + vector v := by
  rw [vector_xor, vector_top_shift hg]

private theorem row_mem_iff (i : Fin 15) (v : BitVec 8) :
    vector v ∈ submoduleOfCodes (moduleBasis i) ↔ inMask (moduleMask i) v = true :=
  (mem_submoduleOfCodes _ v).trans (inMask_span v _).symm

private theorem card_of_row {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {a : Fin 15}
    (ha : ∀ v, vector v ∈ M ↔ inMask (moduleMask a) v = true) :
    Nat.card M = axisCodeCount a :=
  card_of_codedSpan M (moduleBasis a) (axis_codedSpan_nodup a).1
    (fun v => (ha v).trans (inMask_span _ _))

private theorem card_fixed_kernel_le {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask)
    {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} (a : Fin 15)
    (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask 13) v = true)
    (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {v : Fin 8 → ZMod 2 // v ∈ K ∧ shift (centralTop hm)⁻¹ v + v ∈ A} ≤
      (fixedKernelCodes a).length := by
  classical
  let e := Equiv.ofBijective vector ⟨vector_injective, vector_surjective⟩
  let f (v : {v : Fin 8 → ZMod 2 // v ∈ K ∧ shift (centralTop hm)⁻¹ v + v ∈ A}) :
      {x : BitVec 8 // x ∈ fixedKernelCodes a} := by
    let x := e.symm v.val
    have hv : vector x = v.val := e.apply_symm_apply v.val
    refine ⟨x, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact (inMask_span x _).mp ((hk x).mp (hv.symm ▸ v.property.1))
    · apply (hA _).mp
      rw [vector_top_difference (g := centralTop hm) rfl, hv]
      exact v.property.2
  apply card_code_list _ f
  intro v w h
  exact Subtype.ext (e.symm.injective (congrArg (fun x => x.val) h))

private theorem card_actor_le {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask)
    {B A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {b a : Fin 15}
    (hb : ∀ v, vector v ∈ B ↔ inMask (moduleMask b) v = true)
    (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {g : G.map elementPermutation // ∀ v ∈ B, shift g⁻¹ v + v ∈ A} ≤
      (actorWords b a).length := by
  classical
  let e := G.equivMapOfInjective elementPermutation elementPermutation_injective
  let f (v : {g : G.map elementPermutation // ∀ v ∈ B, shift g⁻¹ v + v ∈ A}) :
      {w : Fin 128 // w ∈ actorWords b a} := by
    let x := e.symm v.val
    have he : v.val.val = elementPermutation x.val := by
      have hh := congrArg Subtype.val (e.apply_symm_apply v.val)
      exact hh.symm
    refine ⟨x.val.val, List.mem_filter.mpr ⟨word_mem_topWords hm _ x.property, ?_⟩⟩
    apply List.all_eq_true.mpr
    intro y hy
    apply (hA _).mp
    rw [vector_top_difference (g := v.val) (w := x.val.val) he y]
    exact v.property _ ((hb _).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan hy)))
  apply card_code_list _ f
  intro g h hh
  apply Subtype.ext
  apply e.symm.injective
  apply Subtype.ext
  have he : (e.symm g.val).val.val = (e.symm h.val).val.val := congrArg (fun x => x.val) hh
  exact elementLabel.injective he

end Erdos1162.BinaryHighTop

namespace Erdos1162.CyclicBlockCoordinates

open TreeSylowEight ExtraspecialBinaryModule BinaryPermutationGeneration BinaryHighTop

/-- The two small denominator rows of the specified high top admit a proper Normal-F
choice for the actual quotient, retaining all lift offsets. -/
theorem high_top_properF_packet {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 8)) (G : Subgroup Element)
    (htop : F.blockPerm.range = G.map elementPermutation)
    (hm : IndexTwoCensus.members G = maskRow 260215927645423530883757052741940396995)
    (hk : ∀ v, vector v ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask (moduleMask 13) v = true)
    (N : Subgroup U) [N.Normal] (a : Fin 15) (ha : a = 0 ∨ a = 1)
    (hA : ∀ v, vector v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right ↔
      inMask (moduleMask a) v = true) :
    ∃ W : Subgroup (U ⧸ N),
      W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let K := F.normalSpace F.blockKernel le_rfl
  let A := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
  let b := bodyRow a
  let c := costRow a
  let B := submoduleOfCodes (moduleBasis b)
  let C := submoduleOfCodes (moduleBasis c)
  let z := centralTop hm
  have hb (v : BitVec 8) : vector v ∈ B ↔ inMask (moduleMask b) v = true := row_mem_iff _ _
  have hc (v : BitVec 8) : vector v ∈ C ↔ inMask (moduleMask c) v = true := row_mem_iff _ _
  have heven (v : Fin 8 → ZMod 2) (hv : (∑ i, v i) = 0) : v ∈ K := by
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hk _).mpr (even_kernel_check x.toFin (by simpa only [BitVec.ofFin_toFin] using hv))
  obtain ⟨l, hl, hl0⟩ := F.exists_zeroOffset_derived_lift htop z (centralTop_mem_derived hm) heven
  obtain ⟨hbK, hcK, haC, hCstable, hzdisp, hBdisp, hcost, hfixed⟩ := properF_check a ha
  apply F.binary_top_properF_packet htop N z (centralTop_mem_center hm) l hl hl0 B C
  · intro v hv
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hk x).mpr (mask_transfer hbK ((hb x).mp hv))
  · intro v hv
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hk x).mpr (mask_transfer hcK ((hc x).mp hv))
  · intro g v hv
    obtain ⟨⟨w⟩, hw, hg⟩ := (g⁻¹ : G.map elementPermutation).property
    have hw' := word_mem_topWords hm w hw
    obtain ⟨x, hx⟩ := vector_surjective v
    rw [← hx] at hv ⊢
    apply linearMap_codedSpan_mem C (shift g) (moduleBasis c) _ x ((mem_submoduleOfCodes _ _).mp hv)
    intro y hy
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hCstable w hw') y hy
    have he := vector_top_shift hg.symm y
    rw [inv_inv] at he
    rw [← he]
    exact (hc _).mpr hs
  · intro v hv
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hc _).mpr (mask_transfer haC ((hA x).mp hv))
  · intro v
    obtain ⟨x, rfl⟩ := vector_surjective v
    rw [← vector_top_difference (g := z) rfl]
    apply (hc _).mpr
    simpa only [BitVec.ofFin_toFin] using List.all_eq_true.mp hzdisp x.toFin (List.mem_finRange _)
  · intro g v hv
    obtain ⟨⟨w⟩, hw, hg⟩ := g.property
    have hw' := word_mem_topWords hm w hw
    obtain ⟨x, hx⟩ := vector_surjective v
    rw [← hx] at hv ⊢
    let D : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := shift g⁻¹ + LinearMap.id
    change D (vector x) ∈ C
    apply linearMap_codedSpan_mem C D (moduleBasis b) _ x ((mem_submoduleOfCodes _ _).mp hv)
    intro y hy
    change shift g⁻¹ (vector y) + vector y ∈ C
    rw [← vector_top_difference hg.symm]
    exact (hc _).mpr (List.all_eq_true.mp (List.all_eq_true.mp hBdisp w hw') y hy)
  · change Nat.card C ≤ Nat.card A * 16
    rw [card_of_row hc, card_of_row hA]
    exact hcost
  · change Nat.card {v : Fin 8 → ZMod 2 // v ∈ K ∧ shift z⁻¹ v + v ∈ A} *
      Nat.card {g : G.map elementPermutation // ∀ v ∈ B, shift g⁻¹ v + v ∈ A} ≤ Nat.card A * 16
    rw [card_of_row hA]
    exact (Nat.mul_le_mul (card_fixed_kernel_le hm a hk hA) (card_actor_le hm hb hA)).trans hfixed

/-- info: 'Erdos1162.CyclicBlockCoordinates.high_top_properF_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms high_top_properF_packet

end Erdos1162.CyclicBlockCoordinates
