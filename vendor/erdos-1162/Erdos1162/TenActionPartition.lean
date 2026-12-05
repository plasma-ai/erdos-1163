module

public import Erdos1162.MinimalBlock
public import Erdos1162.EvenTwoLabelComparator
public import Erdos1162.OddComparatorInstances
public import Erdos1162.PrimitiveCommutativeMinimalNormal
import Mathlib.Tactic.IntervalCases

/-!
# Block structure of transitive groups on ten points

Every transitive group on ten points is primitive, has minimal blocks of two points, or has two
minimal blocks of five points (`transitive_ten_actual_block_partition`). With two blocks of five
points, the group has a two-label comparator or its block component has a normal subgroup of order
five (`original_ten_five_block_comparator_or_normal_cycle`), and a two-label comparator gives the
even and odd polynomial forward bounds (`ten_two_label_comparator_polynomial`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- The literal local group has a system of minimal two-point blocks. -/
def HasOriginalTenPairBlock (U : Subgroup (Perm (Fin 10))) : Prop :=
  ∃ (_ht : IsPretransitive U (Fin 10)) (x : Fin 10) (B : Set (Fin 10)),
    IsMinimalBlock U x B ∧ Nat.card B = 2

/-- The literal local group has two five-point minimal blocks. -/
def HasOriginalTenFiveBlock (U : Subgroup (Perm (Fin 10))) : Prop :=
  ∃ (_ht : IsPretransitive U (Fin 10)) (x : Fin 10) (B : Set (Fin 10)),
    IsMinimalBlock U x B ∧ Nat.card B = 5 ∧ Nat.card (blockSystem U B) = 2

/-- Every ten-point transitive group is primitive or has a minimal block
of size two or five. -/
theorem transitive_ten_actual_block_partition (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] :
    IsPreprimitive U (Fin 10) ∨ HasOriginalTenPairBlock U ∨ HasOriginalTenFiveBlock U := by
  by_cases hU : IsPreprimitive U (Fin 10)
  · exact Or.inl hU
  let x : Fin 10 := 0
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hU x
  have hf := hB.two_le_card
  have ht := hB.two_le_card_blockSystem
  have hprod : Nat.card B * Nat.card (blockSystem U B) = 10 := by
    simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hd : Nat.card B ∣ 10 := ⟨Nat.card (blockSystem U B),hprod.symm⟩
  have hm := Nat.le_of_dvd (by decide : 0 < 10) hd
  have hcases : Nat.card B = 2 ∨
      (Nat.card B = 5 ∧ Nat.card (blockSystem U B) = 2) := by
    interval_cases Nat.card B <;> omega
  exact Or.inr (hcases.imp (fun h => ⟨inferInstance,x,B,hB,h⟩)
    (fun h => ⟨inferInstance,x,B,hB,h⟩))

/-- A transitive five-point block component gives either a two-label
comparison or a normal subgroup of order five in that actual component. -/
theorem original_ten_five_block_comparator_or_normal_cycle (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] {x : Fin 10} {B : Set (Fin 10)} (hB : IsMinimalBlock U x B)
    (hF : Nat.card B = 5) :
    HasTwoLabelComparator U ∨
      ∃ P : Subgroup (inducedGroup (stabilizer U B) B), P.Normal ∧ Nat.card P = 5 := by
  let D := inducedGroup (stabilizer U B) B
  let hP := hB.isPreprimitive_inducedGroup
  let : IsPreprimitive D B := hP
  let y : B := ⟨x,hB.mem⟩
  have hdiv : 5 ∣ Nat.card D := by
    have h := (stabilizer D y).index_dvd_card
    rwa [index_stabilizer_of_transitive,hF] at h
  let : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp
    ((by decide : 1 < 5).trans_le (Nat.le_of_dvd Nat.card_pos hdiv))
  obtain ⟨S,hSn,hS,hmin⟩ := exists_nontrivial_minimal_normal_subgroup D
  let := hSn
  by_cases hcomm : IsMulCommutative S
  · let := hcomm
    exact Or.inr ⟨S,hSn,(Nat.card_congr (primitive_commutative_normal_eval_equiv hP y S hS)).trans hF⟩
  · let T := hB.canonicalLabelling
    have he : T.blockMap ⁻¹' {T.baseLabel} = B := T.baseBlock_eq_preimage.symm
    have hcomp := hasTwoLabelComparator_of_nonaffine_original_block (v := 8)
      U T.blockMap T.blockMap.map_smul T.baseLabel (he.symm ▸ hB.two_le_card)
      hB.two_le_card_blockSystem
    rw [he] at hcomp
    exact Or.inl (hcomp S hP hmin hcomm)

/-- The structural comparator gives forward bounds in both ambient parities. -/
theorem ten_two_label_comparator_polynomial (U : Subgroup (Perm (Fin 10)))
    (h : HasTwoLabelComparator U) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨v,hv,C,D,d,hcomp⟩ := h
  exact ⟨even_short_comparator_polynomial (by omega) U C hcomp,
    odd_short_comparator_polynomial hv U C hcomp⟩

end Erdos1162

/-- info: 'Erdos1162.transitive_ten_actual_block_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_ten_actual_block_partition

/-- info: 'Erdos1162.original_ten_five_block_comparator_or_normal_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.original_ten_five_block_comparator_or_normal_cycle
