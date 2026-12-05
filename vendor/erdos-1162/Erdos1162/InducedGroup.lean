module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# Induced permutation groups

The group induced by a group `G` acting on a set `Y` is the image of the action homomorphism
`G →* Sym(Y)`. It is a group of permutations of `Y`, acting faithfully by evaluation, and the
action homomorphism maps `G` onto it. It is transitive or primitive exactly when `G` is.
-/

@[expose] public section

namespace Erdos1162

open MulAction

variable (G Y : Type*) [Group G] [MulAction G Y]

/-- The group induced by `G` on `Y`: the image of the action homomorphism `G →* Sym(Y)`, a
subgroup of the permutations of `Y` acting by evaluation. -/
def inducedGroup : Subgroup (Equiv.Perm Y) :=
  (toPermHom G Y).range

/-- The action homomorphism `G →* inducedGroup G Y` onto the induced group, sending `g` to the
permutation `y ↦ g • y`. -/
def toInducedGroup : G →* inducedGroup G Y :=
  (toPermHom G Y).rangeRestrict

variable {G Y}

/-- The permutation induced by `g` sends `y` to `g • y`. -/
@[simp]
theorem coe_toInducedGroup_apply (g : G) (y : Y) :
    (toInducedGroup G Y g : Equiv.Perm Y) y = g • y :=
  rfl

/-- The permutation induced by `g` acts on `y` as `g` does. -/
@[simp]
theorem toInducedGroup_smul (g : G) (y : Y) : toInducedGroup G Y g • y = g • y :=
  rfl

/-- The action homomorphism maps `G` onto the induced group. -/
theorem toInducedGroup_surjective : Function.Surjective (toInducedGroup G Y) :=
  (toPermHom G Y).rangeRestrict_surjective

/-- The induced group acts faithfully by evaluation. -/
theorem faithfulSMul_inducedGroup : FaithfulSMul (inducedGroup G Y) Y :=
  inferInstance

/-- The induced group of a transitive action is transitive. -/
instance isPretransitive_inducedGroup [IsPretransitive G Y] :
    IsPretransitive (inducedGroup G Y) Y where
  exists_smul_eq y z := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G y z
    exact ⟨toInducedGroup G Y g, rfl⟩

/-- The induced group is primitive exactly when `G` is. -/
theorem isPreprimitive_inducedGroup_iff :
    IsPreprimitive (inducedGroup G Y) Y ↔ IsPreprimitive G Y :=
  (isPreprimitive_congr (f := (⟨id, fun _ _ => rfl⟩ : Y →ₑ[toInducedGroup G Y] Y))
    toInducedGroup_surjective Function.bijective_id).symm

end Erdos1162
