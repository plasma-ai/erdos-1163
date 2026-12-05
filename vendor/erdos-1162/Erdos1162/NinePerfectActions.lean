module

public import Erdos1162.MinimalBlock
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.GroupAction.Jordan
import all Erdos1162.NaturalFourDerivedKernel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Perfect transitive groups of degree nine

`perfect_transitive_nine_isPreprimitive` shows that a perfect transitive action on nine points is
primitive, and `perfect_nine_le_alternating` that a perfect subgroup of `S₉` lies in `A₉`.
`perfect_transitive_nine_cycle_exclusions` shows that a perfect transitive subgroup of `S₉` whose
order is prime to five contains no three-cycle and no element of order five.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- A transitive perfect action on nine points is primitive, since any
nontrivial block system would give a nontrivial action on three blocks. -/
theorem perfect_transitive_nine_isPreprimitive
    (G : Type) [Group G] [Finite G] [Group.IsPerfect G]
    [MulAction G (Fin 9)] [IsPretransitive G (Fin 9)] :
    IsPreprimitive G (Fin 9) := by
  classical
  by_contra h
  obtain ⟨K,hK,hKt⟩ := exists_covBy_stabilizer h (0 : Fin 9)
  have hB := isMinimalBlock_orbit hK hKt
  have hF := hB.two_le_card
  have hQ := hB.two_le_card_blockSystem
  have hprod := hB.card_mul_card_blockSystem
  rw [card_blockSystem_orbit hK.le] at hQ hprod
  change 2 ≤ Nat.card (G ⧸ K) at hQ
  change _ * Nat.card (G ⧸ K) = _ at hprod
  rw [Nat.card_fin] at hprod
  have hQle : Nat.card (G ⧸ K) ≤ 4 := by
    have he := (Nat.mul_le_mul_right (Nat.card (G ⧸ K)) hF).trans_eq hprod
    omega
  have hcard : Nat.card (G ⧸ K) = 3 := by
    interval_cases h : Nat.card (G ⧸ K) <;> omega
  let e := Finite.equivFinOfCardEq hcard
  let f := e.permCongrHom.toMonoidHom.comp (toPermHom G (G ⧸ K))
  let : Group.IsPerfect f.range := Group.IsPerfect.range f
  let : Group.IsSolvable (Perm (Fin 3)) := ⟨⟨2,symmetric_three_secondDerived_eq_bot⟩⟩
  have hsub : Subsingleton f.range := not_nontrivial_iff_subsingleton.mp (fun ht => by
    let := ht
    exact Group.IsPerfect.not_isSolvable f.range inferInstance)
  obtain ⟨g,hg⟩ := exists_smul_eq G (e.symm (0 : Fin 3)) (e.symm (1 : Fin 3))
  have hf : f g = 1 := congrArg Subtype.val (hsub.elim (f.rangeRestrict g) 1)
  have hg' : f g 0 = 1 := by
    change e (g • e.symm (0 : Fin 3)) = 1
    rw [hg,e.apply_symm_apply]
  rw [hf] at hg'
  exact (by decide : (0 : Fin 3) ≠ 1) hg'

/-- A perfect subgroup of the nine-point symmetric group consists of even
permutations. -/
theorem perfect_nine_le_alternating
    (M : Subgroup (Perm (Fin 9))) [Group.IsPerfect M] :
    M ≤ alternatingGroup (Fin 9) := by
  let f := Perm.sign.comp M.subtype
  let : Group.IsPerfect f.range := Group.IsPerfect.range f
  intro g hg
  apply Perm.mem_alternatingGroup.mpr
  exact congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict ⟨g,hg⟩) 1)

/-- A perfect transitive group of degree nine whose order has no factor
five has neither a three-cycle nor an element of order five. -/
theorem perfect_transitive_nine_cycle_exclusions
    (M : Subgroup (Perm (Fin 9))) [Group.IsPerfect M] [IsPretransitive M (Fin 9)]
    (hfive : ¬ 5 ∣ Nat.card M) :
    (∀ g ∈ M, ¬ g.IsThreeCycle) ∧ (∀ g ∈ M, orderOf g ≠ 5) := by
  constructor
  · intro g hg h3
    have hA := Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
      (perfect_transitive_nine_isPreprimitive M) h3 hg
    apply hfive
    have hd : 5 ∣ Nat.card (alternatingGroup (Fin 9)) := by
      rw [nat_card_alternatingGroup,Nat.card_fin]
      decide
    exact hd.trans (Subgroup.card_dvd_of_le hA)
  · intro g hg ho
    apply hfive
    have hd := orderOf_dvd_natCard (⟨g,hg⟩ : M)
    have horder : orderOf (⟨g,hg⟩ : M) = 5 := (Subgroup.orderOf_coe _).symm.trans ho
    rwa [horder] at hd

/-- info: 'Erdos1162.perfect_transitive_nine_cycle_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perfect_transitive_nine_cycle_exclusions

end Erdos1162
