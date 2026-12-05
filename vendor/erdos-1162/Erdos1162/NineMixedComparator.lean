module

public import Erdos1162.TripleBlockTernaryChart
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Six-label sign comparator for nine-point triple blocks

For a transitive `U ≤ S₉` with a three-point minimal block, defines `nineTripleSignPermutation`, the
action of the sign quotient on two sign labels over each of the three blocks, and proves it
injective (`nineTripleSignPermutation_injective`). `nine_triple_block_isSolvable` shows that such
`U` is solvable, since the translation kernel and the sign axis are abelian and the top acts on
three points.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

include hB in
private theorem nine_triple_block_count (hsize : Nat.card B = 3) : Nat.card (blockSystem U B) = 3 := by
  have h := hB.card_mul_card_blockSystem
  rw [hsize,Nat.card_fin] at h
  omega

include hB in
private noncomputable def nineTripleSignLabels (hsize : Nat.card B = 3) : ℤˣ × blockSystem U B ≃ Fin 6 :=
  Finite.equivFinOfCardEq (by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,
      nine_triple_block_count U hB hsize])

/-- The actual sign quotient acts on two sign labels over each of the three
original blocks. -/
noncomputable def nineTripleSignPermutation :
    (U ⧸ ((WreathProduct.map (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype)).comp
      (tripleBlockWreath U hB hsize)).ker) →* Perm (Fin 6) :=
  (nineTripleSignLabels U hB hsize).permCongrHom.toMonoidHom.comp
    ((WreathProduct.toPerm ℤˣ (inducedGroup U (blockSystem U B)) (blockSystem U B) ℤˣ).comp
      (tripleBlockSignWreath U hB hsize))

theorem nineTripleSignPermutation_injective : Function.Injective (nineTripleSignPermutation U hB hsize) :=
  (nineTripleSignLabels U hB hsize).permCongrHom.injective.comp
    (WreathProduct.toPerm_injective.comp (QuotientGroup.kerLift_injective _))

include hB in
/-- An imprimitive nine-point action with three-point minimal blocks is
solvable. The original translation kernel and the sign axis are abelian,
and the top acts on three points. -/
theorem nine_triple_block_isSolvable (hsize : Nat.card B = 3) : Group.IsSolvable U := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ρ := tripleBlockWreath U hB hsize
  let L := (tripleBlockComponentMap U hsize).range
  let σ := Perm.sign.comp L.subtype
  let K := ((WreathProduct.map σ).comp ρ).ker
  let e := quartetTernaryKernelEquiv L (tripleBlockComponent_three_dvd U hB hsize)
  let : IsMulCommutative K := isMulCommutative_iff.mpr fun a b => by
    apply WreathProduct.pi_kernelCoordinate_injective (tripleBlockWreath_injective U hB hsize) σ
    funext i
    let f := WreathProduct.kernelCoordinate ρ σ i
    calc
      f (a*b) = f a*f b := map_mul f a b
      _ = f b*f a := e.injective ((map_mul e (f a) (f b)).trans
        ((mul_comm _ _).trans (map_mul e (f b) (f a)).symm))
      _ = f (b*a) := (map_mul f b a).symm
  let T := inducedGroup U (blockSystem U B)
  let : Group.IsSolvable (Perm (blockSystem U B)) := Perm.isSolvable (by
    rw [nine_triple_block_count U hB hsize]
    decide)
  let : Group.IsSolvable (U ⧸ K) := by
    let φ := tripleBlockSignWreath U hB hsize
    let f : (U ⧸ K) →* T := wreathTopHom φ
    have hφ : Function.Injective φ := QuotientGroup.kerLift_injective _
    let : IsMulCommutative f.ker := isMulCommutative_iff.mpr fun a b => by
      have ha : (φ a.val).right = 1 := a.property
      have hb : (φ b.val).right = 1 := b.property
      apply Subtype.ext
      apply hφ
      change φ (a.val*b.val) = φ (b.val*a.val)
      rw [map_mul,map_mul]
      apply SemidirectProduct.ext
      · funext i
        simp only [mul_left_apply,ha,hb,inv_one,one_smul]
        exact mul_comm _ _
      · simp only [SemidirectProduct.mul_right,ha,hb]
    exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])
  exact Group.isSolvable_of_subgroup_quotient K

/-- info: 'Erdos1162.nineTripleSignPermutation_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nineTripleSignPermutation_injective

/-- info: 'Erdos1162.nine_triple_block_isSolvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_triple_block_isSolvable

end Erdos1162
