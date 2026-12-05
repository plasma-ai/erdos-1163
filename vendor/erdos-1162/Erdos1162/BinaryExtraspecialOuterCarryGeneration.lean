module

public import Erdos1162.BinaryExtraspecialOuterCarryWords
public import Erdos1162.BinaryExtraspecialCarryGeneration
public import Erdos1162.BinaryExtraspecialK14Orientation
public import Erdos1162.BinaryPairFrameSplitAction
public import Erdos1162.BinaryPairCanonicalLabels
public import Erdos1162.NumberedBinaryPairFrame

/-!
# Six generators of the split extraspecial top action

Labels the sixteen outer points as pairs `(i, b) ∈ Fin 8 × ZMod 2` (`pairLabels`) and writes the six
literal generator rows as two flips and four zero-offset top lifts (`generators_apply_pairLabels`).
When the zero lifts fill the top, the block image is `finBlock` and the kernel normal space is the
literal K14 module, the six rows generate the labelled action
(`closure_generators_eq_map_of_zeroLiftTop`), so they generate the top range of the relabelled outer
coordinates (`reindex_top_range_eq_closure_generators`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialOuterCarry

open Equiv ExtraspecialBinaryModule CyclicBlockCoordinates TreeSylowEight

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A pair index occupies the low three bits and the translation bit is high. -/
abbrev pairLabels : (Fin 8 × ZMod 2) ≃ Fin 16 := eightPairPointIndex

theorem pairLabels_val (i : Fin 8) (b : ZMod 2) :
    (pairLabels (i,b)).val = i.val + 8*b.val := by
  revert i b
  decide +kernel

abbrev pointLabels {X : Type} {T : Subgroup (Perm X)} (E : CyclicBlockCoordinates T 2 (Fin 8)) :
    X ≃ Fin 16 := E.octetPointLabels

/-- The six checked rows consist of two flips and four zero-offset top lifts. -/
def generatorTop (i : Fin 6) : Perm (Fin 8) :=
  Fin.addCases (fun _ : Fin 2 => 1) (fun j : Fin 4 => action (word (carryGenerator j))) i

def generatorOffset (i : Fin 6) : Fin 8 → ZMod 2 :=
  Fin.addCases (fun j : Fin 2 => vector (![15,204] j)) (fun _ : Fin 4 => 0) i

private def generatorTopPoint (i : Fin 6) : Fin 8 → Fin 8 :=
  Fin.addCases (fun _ : Fin 2 => id) (fun j : Fin 4 => bitAction (carryGenerator j)) i

private theorem generatorTop_apply (i : Fin 6) (j : Fin 8) :
    generatorTop i j = generatorTopPoint i j := by
  refine Fin.addCases (m := 2) (n := 4) (fun k => ?_) (fun k => ?_) i
  · simp [generatorTop,generatorTopPoint]
  · simpa only [generatorTop,generatorTopPoint,Fin.addCases_right] using
      action_word_eq_bitAction (carryGenerator k) j

private theorem generatorImages_on_pairs : ∀ (i : Fin 6) (j : Fin 8) (b : ZMod 2),
    generatorImages i (pairLabels (j,b)) =
      pairLabels (generatorTopPoint i j,b + generatorOffset i j) := by
  decide +kernel

theorem generators_apply_pairLabels (i : Fin 6) (j : Fin 8) (b : ZMod 2) :
    generators i (pairLabels (j,b)) =
      pairLabels (generatorTop i j,b + generatorOffset i j) := by
  rw [generatorTop_apply]
  exact generatorImages_on_pairs i j b

private def pureTop : Perm (Fin 8) →* Perm (Fin 16) where
  toFun p := pairLabels.permCongr (p.prodCongr (Equiv.refl (ZMod 2)))
  map_one' := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
    simp
  map_mul' p q := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
    simp [Perm.mul_apply]

private def flip (w : BitVec 8) : Perm (Fin 16) :=
  pairLabels.permCongr (binaryFibreShift (vector w))

private theorem pureTop_apply (p : Perm (Fin 8)) (j : Fin 8) (b : ZMod 2) :
    pureTop p (pairLabels (j,b)) = pairLabels (p j,b) := by
  simp [pureTop]

private theorem flip_apply (w : BitVec 8) (j : Fin 8) (b : ZMod 2) :
    flip w (pairLabels (j,b)) = pairLabels (j,b+vector w j) := by
  rw [flip,Equiv.permCongr_apply,Equiv.symm_apply_apply,binaryFibreShift_apply]

private theorem flip_zero : flip 0 = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [flip_apply,vector_zero,Pi.zero_apply,add_zero]
  rfl

private theorem flip_xor (w v : BitVec 8) : flip (w ^^^ v) = flip w * flip v := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [Perm.mul_apply,flip_apply,flip_apply,flip_apply,vector_xor,Pi.add_apply]
  congr 1
  exact Prod.ext rfl (by ac_rfl)

private theorem gen_flip_zero : generators 0 = flip 15 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [generators_apply_pairLabels,flip_apply]
  rfl

private theorem gen_flip_one : generators 1 = flip 204 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [generators_apply_pairLabels,flip_apply]
  rfl

private theorem gen_pureTop (i : Fin 4) :
    generators (Fin.natAdd 2 i) = pureTop (action (word (carryGenerator i))) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [generators_apply_pairLabels,pureTop_apply]
  simp only [generatorTop,generatorOffset,Fin.addCases_right,Pi.zero_apply,add_zero]

private theorem flip_third :
    flip 240 = generators 3 * flip 15 * (generators 3)⁻¹ := by
  apply Equiv.ext
  have h : ∀ q : Fin 16, flip 240 q =
      (generators 3 * flip 15 * (generators 3)⁻¹) q := by decide +kernel
  exact h

private theorem flip_basis_covers : ∀ w : Fin 256,
    inMask k14Masks.1 (BitVec.ofFin w) = true → ∃ a b c : Bool,
      BitVec.ofFin w = ((if a then 15 else 0) ^^^ (if b then 204 else 0) ^^^ (if c then 240 else 0) :
        BitVec 8) := by
  decide +kernel

private theorem flip_mem_closure (w : BitVec 8) (hw : inMask k14Masks.1 w = true) :
    flip w ∈ Subgroup.closure (Set.range generators) := by
  let C := Subgroup.closure (Set.range generators)
  have hG (i : Fin 6) : generators i ∈ C := Subgroup.subset_closure ⟨i,rfl⟩
  have h0 : flip 15 ∈ C := gen_flip_zero ▸ hG 0
  have h1 : flip 204 ∈ C := gen_flip_one ▸ hG 1
  have h2 : flip 240 ∈ C := by
    rw [flip_third]
    exact C.mul_mem (C.mul_mem (hG 3) h0) (C.inv_mem (hG 3))
  obtain ⟨a,b,c,h⟩ := flip_basis_covers w.toFin (by simpa using hw)
  have hif (a : Bool) (z : BitVec 8) (hz : flip z ∈ C) : flip (if a then z else 0) ∈ C := by
    cases a
    · simpa only [Bool.false_eq_true,ite_false,flip_zero] using C.one_mem
    · exact hz
  rw [show w = _ from (BitVec.ofFin_toFin w).symm.trans h,flip_xor,flip_xor]
  exact C.mul_mem (C.mul_mem (hif a 15 h0) (hif b 204 h1)) (hif c 240 h2)

private theorem pureTop_mem_closure (p : Perm (Fin 8)) (hp : p ∈ ExtraspecialBlock.finBlock) :
    pureTop p ∈ Subgroup.closure (Set.range generators) := by
  let C := Subgroup.closure (Set.range generators)
  have h : ExtraspecialBlock.finBlock ≤ C.comap pureTop := by
    rw [← closure_carryGenerator_actions_eq_finBlock]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change pureTop (action (word (carryGenerator i))) ∈ C
    rw [← gen_pureTop]
    exact Subgroup.subset_closure ⟨_,rfl⟩
  exact h hp

private theorem mapped_apply {X : Type} {T : Subgroup (Perm X)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (u : T) (j : Fin 8) (b : ZMod 2) :
    ((pointLabels E).permCongrHom u.val) (pairLabels (j,b)) =
      pairLabels (E.blockPerm u j,b + E.displacement u j) := by
  change pairLabels (E.coordinateEquiv.symm (u.val (E.coordinateEquiv (pairLabels.symm (pairLabels (j,b)))))) = _
  rw [pairLabels.symm_apply_apply,← E.affinePerm_blockPerm_displacement u,
    E.affinePerm_coordinateEquiv,E.coordinateEquiv.symm_apply_apply]

private theorem generatorTop_mem (i : Fin 6) : generatorTop i ∈ ExtraspecialBlock.finBlock := by
  refine Fin.addCases (m := 2) (n := 4) (fun j => ?_) (fun j => ?_) i
  · simpa only [generatorTop,Fin.addCases_left] using ExtraspecialBlock.finBlock.one_mem
  · rw [generatorTop,Fin.addCases_right,← closure_carryGenerator_actions_eq_finBlock]
    exact Subgroup.subset_closure ⟨j,rfl⟩

/-- The six literal rows generate the same split extraspecial action in the labelled points. -/
theorem closure_generators_eq_map_of_zeroLiftTop {X : Type} {T : Subgroup (Perm X)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔
      inMask k14Masks.1 w = true) :
    Subgroup.closure (Set.range generators) = T.map (pointLabels E).permCongrHom := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    have hmem : generatorOffset i ∈ E.normalSpace E.blockKernel le_rfl := by
      refine Fin.addCases (m := 2) (n := 4) (fun j => ?_) (fun j => ?_) i
      · rw [generatorOffset,Fin.addCases_left,hK]
        have h : ∀ j : Fin 2, inMask k14Masks.1 (![15,204] j) = true := by decide +kernel
        exact h j
      · simpa only [generatorOffset,Fin.addCases_right] using
          (E.normalSpace E.blockKernel le_rfl).zero_mem
    obtain ⟨u,hu,hu'⟩ := E.exists_with_top_offset_of_zeroLiftTop hzero _
      (htop.symm ▸ generatorTop_mem i) _ hmem
    refine ⟨u.val,u.property,Equiv.ext fun x => ?_⟩
    obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
    change ((pointLabels E).permCongrHom u.val) (pairLabels (j,b)) = _
    rw [mapped_apply E u,hu,hu',generators_apply_pairLabels]
  · rintro _ ⟨u,hu,rfl⟩
    let v : T := ⟨u,hu⟩
    obtain ⟨w,hw⟩ := vector_surjective (E.displacement v)
    have hp : E.blockPerm v ∈ ExtraspecialBlock.finBlock := htop ▸ ⟨v,rfl⟩
    have hAffine : E.affinePerm (E.blockPerm v) (E.displacement v) ∈ T := by
      rw [E.affinePerm_blockPerm_displacement]
      exact v.property
    have hmem : E.displacement v ∈ E.normalSpace E.blockKernel le_rfl :=
      ((E.affinePerm_mem_iff_of_zeroLiftTop hzero _ _).mp hAffine).2
    have hflip := flip_mem_closure w ((hK w).mp (hw.symm ▸ hmem))
    have he : (pointLabels E).permCongrHom u = pureTop (E.blockPerm v) * flip w := by
      apply Equiv.ext
      intro x
      obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
      change ((pointLabels E).permCongrHom v.val) (pairLabels (j,b)) = _
      rw [mapped_apply E v,Perm.mul_apply,flip_apply,pureTop_apply,hw]
    change (pointLabels E).permCongrHom u ∈ Subgroup.closure (Set.range generators)
    rw [he]
    exact (Subgroup.closure (Set.range generators)).mul_mem (pureTop_mem_closure _ hp) hflip

/-- Relabelling the outer blocks by the split inner frame identifies the exact top range. -/
theorem reindex_top_range_eq_closure_generators {X I : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hzero : E.zeroLiftTop = ⊤) (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔
      inMask k14Masks.1 w = true) :
    (F.relabelBlocks (pointLabels E)).blockPerm.range = Subgroup.closure (Set.range generators) := by
  rw [closure_generators_eq_map_of_zeroLiftTop E hzero htop hK]
  exact F.reindex_range_blockPerm (pointLabels E)

/-- info: 'Erdos1162.ExtraspecialOuterCarry.reindex_top_range_eq_closure_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reindex_top_range_eq_closure_generators

end Erdos1162.ExtraspecialOuterCarry
