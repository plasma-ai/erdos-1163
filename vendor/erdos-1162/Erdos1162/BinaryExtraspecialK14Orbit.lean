module

public import Erdos1162.BinaryExtraspecialK14Orientation
public import Erdos1162.BinaryExtraspecialPairProducts
public import Erdos1162.BinaryPairFrameSplitAction
public import Erdos1162.BinaryPairWidth
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

/-!
# Orbit certificate for the K14 model state

The K14 model `state` has order 1024 and `radical` has order 64. Each `layerAction i` displaces the
state into the radical, and the displacements for `i = 1` fill the radical. In an extraspecial K14
frame with zero-offset lifts of the whole top, one triple of group elements separates all functions
with physical layers outside the state modulo the radical, and the physical image of the
augmentation of `M` equals the radical if `state ≤ M.map (physicalLayers F)` and that augmentation
has order at most 64.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialK14

open Equiv ExtraspecialBinaryModule TreeSylowEight BinaryPermutationGeneration
open ExtraspecialBlock (finBlock)

abbrev Layer := Fin 8 → ZMod 2
abbrev Layers := Layer × Layer

def stateLow : List (BitVec 8) := [3,129,65,33,17,9,5]
def stateHigh : List (BitVec 8) := [15,204,60]
def radicalLow : List (BitVec 8) := [3,149,85,48,12]
def radicalHigh : List (BitVec 8) := [255]

/-- The model state in the order zero values, then pair sums. -/
def state : Submodule (ZMod 2) Layers :=
  (submoduleOfCodes stateLow).prod (submoduleOfCodes stateHigh)

/-- The literal radical in the same pair-layer coordinates. -/
def radical : Submodule (ZMod 2) Layers :=
  (submoduleOfCodes radicalLow).prod (submoduleOfCodes radicalHigh)

def sectionWords (c : Fin 64) : BitVec 8 × BitVec 8 :=
  (if c.val.testBit 0 then 1 else 0,
    (if c.val.testBit 1 then 1 else 0) |||
    (if c.val.testBit 2 then 4 else 0) |||
    (if c.val.testBit 3 then 8 else 0) |||
    (if c.val.testBit 4 then 16 else 0) |||
    (if c.val.testBit 5 then 64 else 0))

/-- Representatives for the quotient by the model state. -/
def sectionValue (c : Fin 64) : Layers := (vector (sectionWords c).1,vector (sectionWords c).2)

/-- The word for the inverse of the top of each chosen actor. -/
def inverseTopWord (i : Fin 3) : Fin 128 := ![0,1,6] i

/-- The offset attached to the source pair of each chosen actor. -/
def sourceOffsetWord (i : Fin 3) : BitVec 8 := ![0,15,60] i

def topPermutation (i : Fin 3) : Perm (Fin 8) := (action (word (inverseTopWord i)))⁻¹

def layerAction (i : Fin 3) : Layers →ₗ[ZMod 2] Layers where
  toFun v :=
    let p := bitAction (inverseTopWord i)
    let b := vector (sourceOffsetWord i)
    (fun j => v.1 (p j) + b (p j) * v.2 (p j),fun j => v.2 (p j))
  map_add' v z := by
    apply Prod.ext <;> funext j
    · simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
      ring
    · rfl
  map_smul' a v := by
    apply Prod.ext <;> funext j
    · let p := bitAction (inverseTopWord i) j
      let b := vector (sourceOffsetWord i) p
      change a * v.1 p + b * (a * v.2 p) = a * (v.1 p + b * v.2 p)
      ring
    · rfl

private def wordAction (i : Fin 3) (v : BitVec 8 × BitVec 8) : BitVec 8 × BitVec 8 :=
  (actWord (inverseTopWord i) (v.1 ^^^ (sourceOffsetWord i &&& v.2)),
    actWord (inverseTopWord i) v.2)

private theorem layerAction_words (i : Fin 3) (a b : BitVec 8) :
    layerAction i (vector a,vector b) =
      (vector (wordAction i (a,b)).1,vector (wordAction i (a,b)).2) := by
  apply Prod.ext <;> funext j
  · let p := bitAction (inverseTopWord i) j
    change vector a p + vector (sourceOffsetWord i) p * vector b p =
      vector (actWord (inverseTopWord i) (a ^^^ (sourceOffsetWord i &&& b))) j
    simp only [vector_actWord,vector_xor,vector_and,Pi.add_apply,Pi.mul_apply,
      action_word_eq_bitAction,p]
  · change vector b (bitAction (inverseTopWord i) j) = vector (actWord (inverseTopWord i) b) j
    simp only [vector_actWord,action_word_eq_bitAction]

private theorem vector_sub_eq_xor (a b : BitVec 8) : vector a - vector b = vector (a ^^^ b) := by
  funext j
  rw [vector_xor,Pi.sub_apply,Pi.add_apply,sub_eq_add_neg]
  rw [show -vector b j = vector b j from (show ∀ x : ZMod 2, -x=x by decide +kernel) _]

private def wordDisplacement (i : Fin 3) (v : BitVec 8 × BitVec 8) : BitVec 8 × BitVec 8 :=
  ((wordAction i v).1 ^^^ v.1,(wordAction i v).2 ^^^ v.2)

private theorem layerAction_sub_words (i : Fin 3) (a b : BitVec 8) :
    layerAction i (vector a,vector b) - (vector a,vector b) =
      (vector (wordDisplacement i (a,b)).1,vector (wordDisplacement i (a,b)).2) := by
  rw [layerAction_words]
  change (vector _ - vector _,vector _ - vector _) = _
  rw [vector_sub_eq_xor,vector_sub_eq_xor]
  rfl

private theorem layerAction_difference_mem_radical (i : Fin 3) (a b : BitVec 8) :
    layerAction i (vector a,vector b) - (vector a,vector b) ∈ radical ↔
      ((wordAction i (a,b)).1 ^^^ a) ∈ codedSpan radicalLow ∧
      ((wordAction i (a,b)).2 ^^^ b) ∈ codedSpan radicalHigh := by
  rw [layerAction_sub_words]
  simp only [radical,Submodule.mem_prod,mem_submoduleOfCodes,wordDisplacement]

private theorem basis_displacements : ∀ i : Fin 3,
    (∀ a ∈ stateLow, (wordAction i (a,0)).1 ^^^ a ∈ codedSpan radicalLow ∧
      (wordAction i (a,0)).2 ^^^ 0 ∈ codedSpan radicalHigh) ∧
    (∀ b ∈ stateHigh, (wordAction i (0,b)).1 ^^^ 0 ∈ codedSpan radicalLow ∧
      (wordAction i (0,b)).2 ^^^ b ∈ codedSpan radicalHigh) := by
  decide +kernel

/-- Each selected actor displaces the state only along the literal radical. -/
theorem layerAction_sub_mem_radical (i : Fin 3) (v : Layers) (hv : v ∈ state) :
    layerAction i v - v ∈ radical := by
  let D : Layers →ₗ[ZMod 2] Layers := layerAction i - LinearMap.id
  change D v ∈ radical
  obtain ⟨a,ha⟩ := vector_surjective v.1
  obtain ⟨b,hb⟩ := vector_surjective v.2
  have hparts : v.1 ∈ submoduleOfCodes stateLow ∧ v.2 ∈ submoduleOfCodes stateHigh := hv
  have ha' := (mem_submoduleOfCodes stateLow a).mp (ha ▸ hparts.1)
  have hb' := (mem_submoduleOfCodes stateHigh b).mp (hb ▸ hparts.2)
  have hlow : D (vector a,0) ∈ radical := by
    let R := radical.comap (D.comp (LinearMap.inl (ZMod 2) Layer Layer))
    change vector a ∈ R
    apply codedSpan_mem R stateLow ?_ a ha'
    intro x hx
    change layerAction i (vector x,0) - (vector x,0) ∈ radical
    rw [← vector_zero,layerAction_difference_mem_radical]
    exact (basis_displacements i).1 x hx
  have hhigh : D (0,vector b) ∈ radical := by
    let R := radical.comap (D.comp (LinearMap.inr (ZMod 2) Layer Layer))
    change vector b ∈ R
    apply codedSpan_mem R stateHigh ?_ b hb'
    intro x hx
    change layerAction i (0,vector x) - (0,vector x) ∈ radical
    rw [← vector_zero,layerAction_difference_mem_radical]
    exact (basis_displacements i).2 x hx
  have he : (vector a,0) + (0,vector b) = v := by
    exact Prod.ext (by simp [ha]) (by simp [hb])
  rw [← he,map_add]
  exact radical.add_mem hlow hhigh

private def radicalLowLifts (i : Fin 5) : BitVec 8 × BitVec 8 :=
  ![(3,51), (65,204), (65,0), (0,51), (192,204)] i

private theorem radicalLowLifts_checked : ∀ i : Fin 5,
    let v := radicalLowLifts i
    v.1 ∈ codedSpan stateLow ∧ v.2 ∈ codedSpan stateHigh ∧
      wordDisplacement 1 v = (radicalLow[i.val]'(by exact i.isLt),0) := by
  decide +kernel

private theorem radicalHighLift_checked :
    (240 : BitVec 8) ∈ codedSpan stateHigh ∧ wordDisplacement 1 (0,240) = (0,255) := by
  decide +kernel

/-- One selected original row generates the whole radical by its state displacements. -/
theorem state_map_selected_displacement_eq_radical :
    state.map (layerAction 1 - LinearMap.id) = radical := by
  let D : Layers →ₗ[ZMod 2] Layers := layerAction 1 - LinearMap.id
  let A := state.map D
  change A = radical
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact layerAction_sub_mem_radical 1 v hv
  · intro v hv
    obtain ⟨a,ha⟩ := vector_surjective v.1
    obtain ⟨b,hb⟩ := vector_surjective v.2
    have hv' : v.1 ∈ submoduleOfCodes radicalLow ∧ v.2 ∈ submoduleOfCodes radicalHigh := hv
    have ha' := (mem_submoduleOfCodes radicalLow a).mp (ha ▸ hv'.1)
    have hb' := (mem_submoduleOfCodes radicalHigh b).mp (hb ▸ hv'.2)
    have hlow : (vector a,0) ∈ A := by
      let R := A.comap (LinearMap.inl (ZMod 2) Layer Layer)
      change vector a ∈ R
      apply codedSpan_mem R radicalLow ?_ a ha'
      intro x hx
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
      let i : Fin 5 := ⟨j,hj⟩
      let z := radicalLowLifts i
      obtain ⟨hza,hzb,hzd⟩ := radicalLowLifts_checked i
      have hd : wordDisplacement 1 z = (x,0) := hzd.trans (congrArg (fun y => (y,0)) he)
      change (vector x,0) ∈ A
      refine Submodule.mem_map.mpr ⟨(vector z.1,vector z.2),⟨?_,?_⟩,?_⟩
      · exact (mem_submoduleOfCodes stateLow _).mpr hza
      · exact (mem_submoduleOfCodes stateHigh _).mpr hzb
      · change layerAction 1 (vector z.1,vector z.2) - (vector z.1,vector z.2) = _
        rw [layerAction_sub_words,hd,vector_zero]
    have hhigh : (0,vector b) ∈ A := by
      let R := A.comap (LinearMap.inr (ZMod 2) Layer Layer)
      change vector b ∈ R
      apply codedSpan_mem R radicalHigh ?_ b hb'
      intro x hx
      have h : x = 255 := by simpa [radicalHigh] using hx
      subst x
      change (0,vector 255) ∈ A
      refine Submodule.mem_map.mpr ⟨(vector 0,vector 240),⟨?_,?_⟩,?_⟩
      · rw [vector_zero]
        exact (submoduleOfCodes stateLow).zero_mem
      · exact (mem_submoduleOfCodes stateHigh _).mpr radicalHighLift_checked.1
      · change layerAction 1 (vector 0,vector 240) - (vector 0,vector 240) = _
        rw [layerAction_sub_words,radicalHighLift_checked.2,vector_zero]
    have he : (vector a,0) + (0,vector b) = v := by
      exact Prod.ext (by simp [ha]) (by simp [hb])
    exact he ▸ A.add_mem hlow hhigh

private theorem card_submoduleOfCodes (L : List (BitVec 8)) (hL : (codedSpan L).Nodup) :
    Nat.card (submoduleOfCodes L) = (codedSpan L).length :=
  card_of_codedSpan _ L hL (mem_submoduleOfCodes L)

theorem card_radical : Nat.card radical = 64 := by
  rw [radical,Nat.card_congr (Submodule.prodEquiv _ _).toEquiv,Nat.card_prod,
    card_submoduleOfCodes radicalLow (by decide +kernel),
    card_submoduleOfCodes radicalHigh (by decide +kernel)]
  decide +kernel

theorem card_state : Nat.card state = 1024 := by
  rw [state,Nat.card_congr (Submodule.prodEquiv _ _).toEquiv,Nat.card_prod,
    card_submoduleOfCodes stateLow (by decide +kernel),
    card_submoduleOfCodes stateHigh (by decide +kernel)]
  decide +kernel

private def joinSectionCode (a : Fin 2) (b : Fin 32) : Fin 64 :=
  ⟨a.val + 2*b.val,by have := a.isLt; have := b.isLt; omega⟩

private theorem sectionWords_join : ∀ (a : Fin 2) (b : Fin 32),
    sectionWords (joinSectionCode a b) =
      ((sectionWords (joinSectionCode a 0)).1,(sectionWords (joinSectionCode 0 b)).2) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem sectionWords_cover : ∀ x : Fin 256,
    (∃ a : Fin 2, BitVec.ofFin x ^^^ (sectionWords (joinSectionCode a 0)).1 ∈ codedSpan stateLow) ∧
    (∃ b : Fin 32, BitVec.ofFin x ^^^ (sectionWords (joinSectionCode 0 b)).2 ∈ codedSpan stateHigh) := by
  decide +kernel

/-- Every element has one of the 64 model section representatives modulo state. -/
theorem exists_sectionValue_sub_mem_state (v : Layers) :
    ∃ c : Fin 64, v - sectionValue c ∈ state := by
  obtain ⟨a,ha⟩ := vector_surjective v.1
  obtain ⟨b,hb⟩ := vector_surjective v.2
  obtain ⟨i,hi⟩ := (sectionWords_cover a.toFin).1
  obtain ⟨j,hj⟩ := (sectionWords_cover b.toFin).2
  refine ⟨joinSectionCode i j,?_⟩
  unfold sectionValue
  rw [sectionWords_join]
  change (v.1 - vector _,v.2 - vector _) ∈ state
  rw [← ha,← hb,vector_sub_eq_xor,vector_sub_eq_xor]
  simpa only [state,Submodule.mem_prod,mem_submoduleOfCodes,BitVec.ofFin_toFin] using And.intro hi hj

theorem topPermutation_mem_finBlock (i : Fin 3) : topPermutation i ∈ finBlock := by
  apply finBlock.inv_mem
  apply (mem_actionWords _).mp
  exact (show ∀ i : Fin 3, inverseTopWord i ∈ actionWords by decide +kernel) i

theorem sourceOffsetWord_in_kernel (i : Fin 3) : inMask k14Masks.1 (sourceOffsetWord i) = true :=
  (show ∀ i : Fin 3, inMask k14Masks.1 (sourceOffsetWord i) = true by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem words_separated :
    ∀ (c : Fin 64), c ≠ 0 → ∀ (i j : Fin 3), i ≠ j →
      let u := wordAction i (sectionWords c)
      let v := wordAction j (sectionWords c)
      ¬ ((u.1 ^^^ v.1) ∈ codedSpan radicalLow ∧ (u.2 ^^^ v.2) ∈ codedSpan radicalHigh) := by
  decide +kernel

/-- One fixed triple separates all 63 nonzero representatives modulo the radical. -/
theorem layerAction_separated (c : Fin 64) (hc : c ≠ 0) (i j : Fin 3) (hij : i ≠ j) :
    layerAction i (sectionValue c) - layerAction j (sectionValue c) ∉ radical := by
  unfold sectionValue
  rw [layerAction_words,layerAction_words]
  change (vector _ - vector _,vector _ - vector _) ∉ radical
  rw [vector_sub_eq_xor,vector_sub_eq_xor]
  simpa only [radical,Submodule.mem_prod,mem_submoduleOfCodes] using words_separated c hc i j hij

/-- The selected images of any vector outside the state remain distinct
modulo the radical. -/
theorem layerAction_separated_of_not_mem_state (v : Layers) (hv : v ∉ state)
    (i j : Fin 3) (hij : i ≠ j) : layerAction i v - layerAction j v ∉ radical := by
  obtain ⟨c,hc⟩ := exists_sectionValue_sub_mem_state v
  have hne : c ≠ 0 := by
    rintro rfl
    have hz : sectionValue 0 = 0 := by
      change (vector 0,vector 0) = (0,0)
      simp only [vector_zero]
    rw [hz,sub_zero] at hc
    exact hv hc
  let D : Layers →ₗ[ZMod 2] Layers := layerAction i - layerAction j
  intro h
  have hv' : D v ∈ radical := h
  have hd : D (v - sectionValue c) ∈ radical := by
    let w := v - sectionValue c
    change layerAction i w - layerAction j w ∈ radical
    have hi := layerAction_sub_mem_radical i w hc
    have hj := layerAction_sub_mem_radical j w hc
    simpa only [sub_sub_sub_cancel_right] using radical.sub_mem hi hj
  rw [map_sub] at hd
  have hs := radical.sub_mem hv' hd
  rw [sub_sub_cancel] at hs
  exact layerAction_separated c hne i j hij hs

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- Read zero values and pair sums on the actual physical pairs. -/
def physicalLayers : (X → ZMod 2) →ₗ[ZMod 2] Layers where
  toFun v := (fun i => v (F.coordinateEquiv (i,0)),F.pairSum v)
  map_add' v z := Prod.ext rfl (F.pairSum.map_add v z)
  map_smul' a v := Prod.ext rfl (F.pairSum.map_smul a v)

private theorem physicalLayers_shift
    (u : U) (i : Fin 3) (ht : F.blockPerm u = topPermutation i)
    (hb : F.displacement u = vector (sourceOffsetWord i)) (v : X → ZMod 2) :
    physicalLayers F (shift u v) = layerAction i (physicalLayers F v) := by
  have htop (j : Fin 8) : F.blockPerm u⁻¹ j = bitAction (inverseTopWord i) j := by
    rw [map_inv,ht,topPermutation,inv_inv,action_word_eq_bitAction]
  have hoff (j : Fin 8) : F.displacement u⁻¹ j = vector (sourceOffsetWord i) (bitAction (inverseTopWord i) j) := by
    rw [F.displacement_inv,hb,← map_inv F.blockPerm,htop,ZMod.neg_eq_self_mod_two]
  apply Prod.ext <;> funext j
  · change v ((u⁻¹ : U).val (F.coordinateEquiv (j,0))) =
      v (F.coordinateEquiv (bitAction (inverseTopWord i) j,0)) +
      vector (sourceOffsetWord i) (bitAction (inverseTopWord i) j) *
        (v (F.coordinateEquiv (bitAction (inverseTopWord i) j,0)) +
          v (F.coordinateEquiv (bitAction (inverseTopWord i) j,1)))
    rw [F.apply_coordinateEquiv,htop,hoff,zero_add]
    rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide +kernel)
      (vector (sourceOffsetWord i) (bitAction (inverseTopWord i) j)) with h | h
    · simp [h]
    · rw [h,one_mul]
      have hd : ∀ a b : ZMod 2, a+(a+b)=b := by decide +kernel
      exact (hd _ _).symm
  · change v ((u⁻¹ : U).val (F.coordinateEquiv (j,0))) + v ((u⁻¹ : U).val (F.coordinateEquiv (j,1))) =
      v (F.coordinateEquiv (bitAction (inverseTopWord i) j,0)) +
        v (F.coordinateEquiv (bitAction (inverseTopWord i) j,1))
    rw [F.apply_coordinateEquiv,F.apply_coordinateEquiv,htop,hoff,zero_add]
    rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide +kernel)
      (vector (sourceOffsetWord i) (bitAction (inverseTopWord i) j)) with h | h
    · simp [h]
    · rw [h,show (1 : ZMod 2)+1=0 by decide +kernel,add_comm]

/-- The three selected rows lift into the original physical group and act by the
same coordinate formulas on every original function. -/
theorem exists_actual_three_rows
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true) :
    ∃ u : Fin 3 → U, ∀ i : Fin 3, ∀ v : X → ZMod 2,
      physicalLayers F (shift (u i) v) = layerAction i (physicalLayers F v) := by
  have hp (i : Fin 3) : topPermutation i ∈ F.blockPerm.range := htop ▸ topPermutation_mem_finBlock i
  have hb (i : Fin 3) : vector (sourceOffsetWord i) ∈ F.normalSpace F.blockKernel le_rfl :=
    (hK _).mpr (sourceOffsetWord_in_kernel i)
  choose u hu using fun i => F.exists_with_top_offset_of_zeroLiftTop hzero
    (topPermutation i) (hp i) (vector (sourceOffsetWord i)) (hb i)
  exact ⟨u,fun i v => physicalLayers_shift F (u i) i (hu i).1 (hu i).2 v⟩

/-- The original group supplies three separated images of every function whose
coordinates are one of the nonzero model representatives. -/
theorem exists_actual_separated_three_rows
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true) :
    ∃ u : Fin 3 → U, ∀ (c : Fin 64), c ≠ 0 → ∀ v : X → ZMod 2,
      physicalLayers F v = sectionValue c → ∀ i j : Fin 3, i ≠ j →
      physicalLayers F (shift (u i) v) - physicalLayers F (shift (u j) v) ∉ radical := by
  obtain ⟨u,hu⟩ := exists_actual_three_rows F hzero htop hK
  refine ⟨u,fun c hc v hv i j hij => ?_⟩
  rw [hu,hu,hv]
  exact layerAction_separated c hc i j hij

/-- The fixed triple lifts to the original group and separates every physical
function outside the model state. -/
theorem exists_actual_separated_three_rows_outside_state
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true) :
    ∃ u : Fin 3 → U, ∀ v : X → ZMod 2, physicalLayers F v ∉ state →
      ∀ i j : Fin 3, i ≠ j →
      physicalLayers F (shift (u i) v) - physicalLayers F (shift (u j) v) ∉ radical := by
  obtain ⟨u,hu⟩ := exists_actual_three_rows F hzero htop hK
  refine ⟨u,fun v hv i j hij => ?_⟩
  rw [hu,hu]
  exact layerAction_separated_of_not_mem_state (physicalLayers F v) hv i j hij

/-- When the original subspace contains lifts of the entire state, its
augmentation contains lifts of the entire literal radical. -/
theorem radical_le_map_augmentation
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : state ≤ M.map (physicalLayers F)) :
    radical ≤ (binaryAugmentation U M).map (physicalLayers F) := by
  obtain ⟨u,hu⟩ := exists_actual_three_rows F hzero htop hK
  intro z hz
  rw [← state_map_selected_displacement_eq_radical] at hz
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp (hM hv)
  refine Submodule.mem_map.mpr ⟨shift (u 1) f + f,Submodule.subset_span ⟨⟨u 1,⟨f,hf⟩⟩,rfl⟩,?_⟩
  rw [map_add,hu]
  change layerAction 1 (physicalLayers F f) + physicalLayers F f =
    layerAction 1 (physicalLayers F f) - physicalLayers F f
  apply Prod.ext <;> funext i <;> exact (show ∀ x y : ZMod 2, x+y=x-y by decide +kernel) _ _

/-- For an actual augmentation of order at most 64, the one-row lower bound
already identifies its entire image in physical coordinates. -/
theorem map_augmentation_eq_radical_of_card_le
    [Finite X] (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : state ≤ M.map (physicalLayers F))
    (hcard : Nat.card (binaryAugmentation U M) ≤ 64) :
    (binaryAugmentation U M).map (physicalLayers F) = radical := by
  let B := binaryAugmentation U M
  let A := B.map (physicalLayers F)
  have hle : radical ≤ A := radical_le_map_augmentation F hzero htop hK M hM
  let f (x : B) : A := ⟨physicalLayers F x.val,Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp a.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hc : Nat.card A ≤ Nat.card radical := by
    rw [card_radical]
    exact (Nat.card_le_card_of_surjective f hf).trans hcard
  exact SetLike.coe_injective ((Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle hc).symm)

/-- info: 'Erdos1162.ExtraspecialK14.map_augmentation_eq_radical_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_augmentation_eq_radical_of_card_le

/-- info: 'Erdos1162.ExtraspecialK14.exists_actual_separated_three_rows_outside_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actual_separated_three_rows_outside_state

/-- info: 'Erdos1162.ExtraspecialK14.exists_actual_separated_three_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actual_separated_three_rows

end Erdos1162.ExtraspecialK14
