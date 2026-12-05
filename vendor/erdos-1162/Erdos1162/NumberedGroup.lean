module

public import Erdos1162.InducedGroup
public import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# Numbered permutation groups

A numbering `e : X ≃ Fin n` of the points of an action of `G` on `X` transports the action to the
numbered points: `λ_e = numberedPermHom G e : G →* S_n` sends `g` to `e ∘ g ∘ e⁻¹`, with
`λ_e(g)(e(x)) = e(g • x)`. Its image is the numbered permutation group
`G_e = numberedGroup G e ≤ S_n`, reached from `G` through the surjection
`π_e = toNumberedGroup G e`. Conjugating `G_e` back by `e⁻¹` gives the group induced by `G` on `X`.
The action of `G` on `X` is transitive or primitive exactly when `G_e` is on `Fin n`, whatever the
kernel of the action. For a faithful action, `π_e` is an isomorphism `G ≃* G_e`.
-/

@[expose] public section

open MulAction

namespace Erdos1162

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] {n : ℕ} (e : X ≃ Fin n)

/-- The homomorphism `λ_e : G →* S_n` of a numbering `e : X ≃ Fin n`, sending `g` to the
permutation `e ∘ g ∘ e⁻¹` of the numbered points. -/
def numberedPermHom : G →* Equiv.Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp (toPermHom G X)

/-- The numbered permutation group `G_e = {e ∘ g ∘ e⁻¹ : g ∈ G} ≤ S_n` of a numbering
`e : X ≃ Fin n`: the image of `λ_e`. -/
def numberedGroup : Subgroup (Equiv.Perm (Fin n)) :=
  (numberedPermHom G e).range

/-- The homomorphism `π_e : G →* G_e`: the homomorphism `λ_e` with codomain its image. -/
def toNumberedGroup : G →* numberedGroup G e :=
  (numberedPermHom G e).rangeRestrict

variable {G e}

/-- `λ_e(g)` sends the number `e(x)` to the number `e(g • x)`. -/
@[simp]
theorem numberedPermHom_apply (g : G) (x : X) : numberedPermHom G e g (e x) = e (g • x) := by
  simp [numberedPermHom, Equiv.permCongr_apply]

/-- `π_e(g)`, as a permutation of `Fin n`, is `λ_e(g)`. -/
@[simp]
theorem coe_toNumberedGroup (g : G) :
    (toNumberedGroup G e g : Equiv.Perm (Fin n)) = numberedPermHom G e g :=
  rfl

/-- `π_e(g)` sends the number `e(x)` to the number `e(g • x)`. -/
theorem coe_toNumberedGroup_apply (g : G) (x : X) :
    (toNumberedGroup G e g : Equiv.Perm (Fin n)) (e x) = e (g • x) :=
  numberedPermHom_apply g x

/-- `π_e(g)` acts on the number `e(x)` as `g` acts on `x`. -/
@[simp]
theorem toNumberedGroup_smul (g : G) (x : X) : toNumberedGroup G e g • e x = e (g • x) :=
  numberedPermHom_apply g x

/-- `π_e` maps `G` onto `G_e`. -/
theorem toNumberedGroup_surjective : Function.Surjective (toNumberedGroup G e) :=
  (numberedPermHom G e).rangeRestrict_surjective

/-- Conjugating the numbered permutation group `G_e` back by `e⁻¹` gives the group induced by `G`
on `X`. -/
theorem map_numberedGroup :
    (numberedGroup G e).map e.symm.permCongrHom.toMonoidHom = inducedGroup G X := by
  ext p
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, by ext x; simp [numberedPermHom, Equiv.permCongr_apply]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨numberedPermHom G e g, ⟨g, rfl⟩, by ext x; simp [numberedPermHom, Equiv.permCongr_apply]⟩

variable (G e) in
/-- The numbering `e`, as a map from `X` to `Fin n` equivariant along `π_e`. -/
def numberingMap : X →ₑ[toNumberedGroup G e] Fin n where
  toFun := e
  map_smul' g x := (toNumberedGroup_smul g x).symm

/-- The numbering, as an equivariant map, sends `x` to `e(x)`. -/
@[simp]
theorem numberingMap_apply (x : X) : numberingMap G e x = e x :=
  rfl

/-- The numbered permutation group `G_e` is transitive on `Fin n` exactly when `G` is transitive on
`X`. -/
theorem isPretransitive_numberedGroup_iff :
    IsPretransitive (numberedGroup G e) (Fin n) ↔ IsPretransitive G X :=
  (isPretransitive_congr (f := numberingMap G e) toNumberedGroup_surjective e.bijective).symm

/-- The numbered permutation group `G_e` is primitive on `Fin n` exactly when `G` is primitive on
`X`. -/
theorem isPreprimitive_numberedGroup_iff :
    IsPreprimitive (numberedGroup G e) (Fin n) ↔ IsPreprimitive G X :=
  (isPreprimitive_congr (f := numberingMap G e) toNumberedGroup_surjective e.bijective).symm

/-- The numbered permutation group of a transitive action is transitive. -/
instance isPretransitive_numberedGroup [IsPretransitive G X] :
    IsPretransitive (numberedGroup G e) (Fin n) :=
  isPretransitive_numberedGroup_iff.mpr inferInstance

section Faithful

variable [FaithfulSMul G X]

/-- For a faithful action, `λ_e` is injective. -/
theorem numberedPermHom_injective : Function.Injective (numberedPermHom G e) :=
  e.permCongrHom.injective.comp MulAction.toPerm_injective

/-- For a faithful action, `π_e` is injective. -/
theorem toNumberedGroup_injective : Function.Injective (toNumberedGroup G e) :=
  (numberedPermHom G e).rangeRestrict_injective_iff.mpr numberedPermHom_injective

variable (G e) in
/-- For a faithful action, `π_e` as an isomorphism `G ≃* G_e`. -/
noncomputable def numberedGroupEquiv : G ≃* numberedGroup G e :=
  MulEquiv.ofBijective (toNumberedGroup G e) ⟨toNumberedGroup_injective, toNumberedGroup_surjective⟩

/-- The isomorphism `G ≃* G_e` sends `g` to `π_e(g)`. -/
@[simp]
theorem numberedGroupEquiv_apply (g : G) : numberedGroupEquiv G e g = toNumberedGroup G e g :=
  rfl

/-- The isomorphism `G ≃* G_e` sends `g` to the permutation `λ_e(g)` of `Fin n`. -/
theorem coe_numberedGroupEquiv_apply (g : G) :
    (numberedGroupEquiv G e g : Equiv.Perm (Fin n)) = numberedPermHom G e g :=
  rfl

variable (G e) in
include e in
/-- A group acting faithfully on a set with a numbering `e : X ≃ Fin n` is finite. -/
theorem finite_of_numbering : Finite G :=
  Finite.of_injective _ (numberedPermHom_injective (e := e))

/-- For a faithful action, `|G_e| = |G|`. -/
theorem card_numberedGroup : Nat.card (numberedGroup G e) = Nat.card G :=
  (Nat.card_congr (numberedGroupEquiv G e).toEquiv).symm

end Faithful

end Erdos1162
