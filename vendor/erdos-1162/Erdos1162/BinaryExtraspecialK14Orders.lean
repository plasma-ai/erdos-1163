module

public import Erdos1162.BinaryExtraspecialNormalFRank
public import Erdos1162.ExtraspecialEightStructure
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic

/-!
# Derived subgroup and center in the K14 case

`extraspecial_k14_derived_center` shows that a 2-group of rank at least six with an eight-block pair
action whose top is the extraspecial block and whose block kernel has order eight has derived
subgroup of order four and center of order at most four.
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction

/-- A rank-six action with actual extraspecial top and pair kernel of order
eight has derived order four and center of order at most four. -/
theorem extraspecial_k14_derived_center {I : Type} [Finite I] {H : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates H 2 (Fin 8)) (hH : IsPGroup 2 H)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock) (hrank : 6 ≤ Group.rank H)
    (hcard : Nat.card E.blockKernel = 8) :
    Nat.card (commutator H) = 4 ∧ Nat.card (Subgroup.center H) ≤ 4 := by
  let : IsPretransitive E.blockPerm.range (Fin 8) := by
    rw [htop]
    exact ⟨ExtraspecialBlock.finBlock_transitive⟩
  obtain ⟨hhead, _, hderived⟩ := E.extraspecial_rank_six_card_profile hH htop hrank
  let D := relativeBurnsideDenominator E.blockKernel
  have hDK : D ≤ E.blockKernel := relativeBurnsideDenominator_le _
  have hR : E.normalSpace D hDK =
      binaryAugmentation ExtraspecialBlock.finBlock (E.normalSpace E.blockKernel le_rfl) := by
    rw [← htop]
    exact E.normalSpace_relativeDenominator_eq_augmentation E.blockKernel le_rfl
  have hSize := D.relIndex_mul_card E.blockKernel
  rw [inf_eq_left.mpr hDK, hcard] at hSize
  change (relativeBurnsideDenominator E.blockKernel).relIndex E.blockKernel * Nat.card D = 8 at hSize
  rw [relativeBurnside_relIndex_eq_pow_normalGen hH, hhead] at hSize
  rw [← hR, E.card_normalSpace_eq D hDK] at hderived
  refine ⟨by omega, ?_⟩
  let Z := Subgroup.center H
  let f := E.blockPerm.rangeRestrict.comp Z.subtype
  let asFlip (z : f.ker) : E.blockKernel :=
    ⟨z.val.val, MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp z.property))⟩
  let ev (z : f.ker) : ZMod 2 := E.displacement (asFlip z) 0
  have hconst (z : f.ker) (i : Fin 8) : E.displacement (asFlip z) i = ev z := by
    obtain ⟨t,ht⟩ := MulAction.exists_smul_eq E.blockPerm.range i (0 : Fin 8)
    obtain ⟨u,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
    have hu : E.blockPerm u i = 0 := ht
    have hui : (E.blockPerm u).symm 0 = i := (E.blockPerm u).symm_apply_eq.mpr hu.symm
    have hconj : MulAut.conjNormal u (asFlip z) = asFlip z := by
      apply Subtype.ext
      change u * z.val.val * u⁻¹ = z.val.val
      rw [Subgroup.mem_center_iff.mp z.val.property u, mul_inv_cancel_right]
    have h := E.displacement_conj u (asFlip z).property (0 : Fin 8)
    change E.displacement (MulAut.conjNormal u (asFlip z)) 0 = _ at h
    rw [hconj, show (E.blockPerm u)⁻¹ (0 : Fin 8) = i from hui] at h
    exact h.symm
  have hinj : Function.Injective ev := by
    intro a b hab
    have hbits : E.displacement (asFlip a) = E.displacement (asFlip b) :=
      funext fun i => (hconst a i).trans (hab.trans (hconst b i).symm)
    have he := E.displacementVector_injective (congrArg Multiplicative.ofAdd hbits)
    have hval : a.val.val = b.val.val := congrArg (fun k : E.blockKernel => k.val) he
    exact Subtype.ext (Subtype.ext hval)
  have hker : Nat.card f.ker ≤ 2 :=
    (Nat.card_le_card_of_injective ev hinj).trans_eq (Nat.card_zmod 2)
  have hrange : f.range ≤ Subgroup.center E.blockPerm.range := by
    intro t ht
    obtain ⟨z,rfl⟩ := ht
    exact Subgroup.map_center_le_center E.blockPerm.rangeRestrict_surjective
      ⟨z.val,z.property,rfl⟩
  have htopZ : Nat.card (Subgroup.center E.blockPerm.range) = 2 := by
    rw [htop, ExtraspecialBlock.card_center_finBlock]
  have htopCard : Nat.card f.range ≤ 2 := (Subgroup.card_le_of_le hrange).trans_eq htopZ
  exact (Subgroup.card_ker_mul_card_range f).symm.trans_le (Nat.mul_le_mul hker htopCard)

/-- info: 'Erdos1162.CyclicBlockCoordinates.extraspecial_k14_derived_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extraspecial_k14_derived_center

end Erdos1162.CyclicBlockCoordinates
