module

public import Erdos1162.BinaryExtraspecialNormalFEnvelopes

/-!
# Code data for the extraspecial full-kernel case

Defines `properF_centralTop`, the nonidentity central element of `finBlock`. If the binary subspace
`A` has membership mask `moduleMask a` for `a = 0` or `a = 1`, `exists_fullProperF_axis_data`
supplies subspaces `B` and `C` with `C` stable and `A ≤ C`. They satisfy the displacement
conditions, the size bound `|C| ≤ 16|A|` and the joint bound on fixed flips and top elements.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock TreeSylowEight BinaryPermutationGeneration

/-- The nonidentity central element of the native extraspecial top. -/
def properF_centralTop : finBlock :=
  ⟨action (word 120), (mem_actionWords 120).mp (by decide +kernel)⟩

private theorem centralWord_commutes (w : Fin 128) :
    blockWordMask.testBit w.val = true → product w 120 = product 120 w := by
  revert w
  decide +kernel

theorem properF_centralTop_mem_center : properF_centralTop ∈ Subgroup.center finBlock := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨w, hw, he⟩ := mem_finBlock_iff_exists_masked_word.mp g.property
  apply Subtype.ext
  change g.val * action (word 120) = action (word 120) * g.val
  rw [he, ←map_mul, ←map_mul, ←word_product, ←word_product, centralWord_commutes w hw]

private def properFBodyRow (a : Fin 15) : Fin 15 := if a = 0 then 9 else 13

private def properFCostRow (a : Fin 15) : Fin 15 := if a = 0 then 8 else 9

private def properFFixedCodes (a : Fin 15) : List (Fin 256) :=
  (List.finRange 256).filter fun x =>
    inMask (moduleMask a) (actWord 120 (BitVec.ofFin x) ^^^ BitVec.ofFin x)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem properF_data_check (a : Fin 15) (ha : a = 0 ∨ a = 1) :
    let b := properFBodyRow a
    let c := properFCostRow a
    moduleMask a ||| moduleMask c = moduleMask c ∧
    (actionWords.all fun w => (moduleBasis c).all fun x =>
      inMask (moduleMask c) (actWord w x)) = true ∧
    ((List.finRange 256).all fun x => inMask (moduleMask c)
      (actWord 120 (BitVec.ofFin x) ^^^ BitVec.ofFin x)) = true ∧
    (actionWords.all fun w => (moduleBasis b).all fun x =>
      inMask (moduleMask c) (actWord w x ^^^ x)) = true ∧
    axisCodeCount c ≤ axisCodeCount a * 16 ∧
    (properFFixedCodes a).length * (axisTrivialWords b a).length ≤ axisCodeCount a * 16 := by
  revert a
  decide +kernel

private theorem vector_word_shift {g : finBlock} {w : Fin 128}
    (hg : g.val = action (word w)) (x : BitVec 8) :
    vector (actWord w x) = shift g⁻¹ (vector x) := by
  funext i
  rw [vector_actWord, shift_apply, inv_inv]
  change vector x (action (word w) i) = vector x (g.val i)
  rw [hg]

private theorem row_mem_iff (i : Fin 15) (x : BitVec 8) :
    vector x ∈ submoduleOfCodes (moduleBasis i) ↔ inMask (moduleMask i) x = true :=
  (mem_submoduleOfCodes _ x).trans (inMask_span x _).symm

private theorem card_of_row {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {a : Fin 15}
    (ha : ∀ x, vector x ∈ M ↔ inMask (moduleMask a) x = true) :
    Nat.card M = axisCodeCount a :=
  card_of_codedSpan M (moduleBasis a) (axis_codedSpan_nodup a).1
    (fun x => (ha x).trans (inMask_span x _))

private theorem card_fixed_z_le (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (a : Fin 15)
    (ha : ∀ x, vector x ∈ A ↔ inMask (moduleMask a) x = true) :
    Nat.card {v : Fin 8 → ZMod 2 // shift properF_centralTop⁻¹ v + v ∈ A} ≤
      (properFFixedCodes a).length := by
  classical
  let e := Equiv.ofBijective vector ⟨vector_injective, vector_surjective⟩
  let f (v : {v : Fin 8 → ZMod 2 // shift properF_centralTop⁻¹ v + v ∈ A}) :
      {x : Fin 256 // x ∈ properFFixedCodes a} := by
    let x := e.symm v.val
    refine ⟨x.toFin, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩⟩
    change inMask (moduleMask a) (actWord 120 (BitVec.ofFin x.toFin) ^^^ BitVec.ofFin x.toFin) =
      true
    rw [BitVec.ofFin_toFin]
    apply (ha _).mp
    rw [vector_word_difference (g := properF_centralTop) rfl]
    have hv : vector x = v.val := e.apply_symm_apply v.val
    rw [hv]
    exact v.property
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    apply e.symm.injective
    have he : (e.symm v.val).toFin = (e.symm w.val).toFin := congrArg (fun y => y.val) h
    exact congrArg BitVec.ofFin he
  exact card_code_list _ f hf

/-- Both small denominator rows admit a proper normal choice with two four-bit bounds. -/
theorem exists_fullProperF_axis_data (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (a : Fin 15)
    (ha : a = 0 ∨ a = 1) (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    ∃ B C : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      Stable finBlock C ∧ A ≤ C ∧
      (∀ v, shift properF_centralTop⁻¹ v + v ∈ C) ∧
      (∀ g : finBlock, ∀ v ∈ B, shift g⁻¹ v + v ∈ C) ∧
      Nat.card C ≤ Nat.card A * 16 ∧
      Nat.card {v : Fin 8 → ZMod 2 // shift properF_centralTop⁻¹ v + v ∈ A} *
        Nat.card {g : finBlock // topAxis B A g} ≤ Nat.card A * 16 := by
  let b := properFBodyRow a
  let c := properFCostRow a
  let B := submoduleOfCodes (moduleBasis b)
  let C := submoduleOfCodes (moduleBasis c)
  obtain ⟨hac, hstable, hcentral, hbody, hcost, hfixed⟩ := properF_data_check a ha
  have hc (x : BitVec 8) : vector x ∈ C ↔ inMask (moduleMask c) x = true := row_mem_iff c x
  have hb (x : BitVec 8) : vector x ∈ B ↔ inMask (moduleMask b) x = true := row_mem_iff b x
  refine ⟨B, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g v hv
    obtain ⟨w, hw, hg⟩ := mem_finBlock_iff_exists_masked_word.mp (g⁻¹ : finBlock).property
    have hw' : w ∈ actionWords := List.mem_filter.mpr ⟨List.mem_finRange _, hw⟩
    obtain ⟨x, hx⟩ := vector_surjective v
    rw [← hx] at hv ⊢
    apply linearMap_codedSpan_mem C (shift g) (moduleBasis c) _ x ((mem_submoduleOfCodes _ _).mp hv)
    intro y hy
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hstable w hw') y hy
    have he := vector_word_shift hg y
    rw [inv_inv] at he
    rw [← he]
    exact (hc _).mpr hs
  · intro v hv
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hc _).mpr (mask_transfer hac ((hA x).mp hv))
  · intro v
    obtain ⟨x, rfl⟩ := vector_surjective v
    rw [← vector_word_difference (g := properF_centralTop) rfl]
    apply (hc _).mpr
    simpa only [BitVec.ofFin_toFin] using
      List.all_eq_true.mp hcentral x.toFin (List.mem_finRange _)
  · intro g v hv
    obtain ⟨w, hw, hg⟩ := mem_finBlock_iff_exists_masked_word.mp g.property
    have hw' : w ∈ actionWords := List.mem_filter.mpr ⟨List.mem_finRange _, hw⟩
    obtain ⟨x, hx⟩ := vector_surjective v
    rw [← hx] at hv ⊢
    let D : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := shift g⁻¹ + LinearMap.id
    change D (vector x) ∈ C
    apply linearMap_codedSpan_mem C D (moduleBasis b) _ x ((mem_submoduleOfCodes _ _).mp hv)
    intro y hy
    have h := List.all_eq_true.mp (List.all_eq_true.mp hbody w hw') y hy
    change shift g⁻¹ (vector y) + vector y ∈ C
    rw [← vector_word_difference hg]
    exact (hc _).mpr h
  · rw [card_of_row hc, card_of_row hA]
    exact hcost
  · rw [card_of_row hA]
    exact (Nat.mul_le_mul (card_fixed_z_le A a hA) (top_axis_le hb hA)).trans hfixed

/-- info: 'Erdos1162.ExtraspecialBinaryModule.exists_fullProperF_axis_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_fullProperF_axis_data

end Erdos1162.ExtraspecialBinaryModule
