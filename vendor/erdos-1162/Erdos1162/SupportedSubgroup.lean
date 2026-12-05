module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-! Supported subgroups of a subgroup of a product of groups.

For a subgroup `S` of the product `∏ i, A i`, the coordinate projection `p_i : S → A i` sends an
element of `S` to its coordinate at `i`, and `S` is subdirect when every coordinate projection is
surjective. The elements of `S` supported on a set `U` of indices, those whose coordinates
outside `U` are trivial, form a normal subgroup `S_U` of `S`. The image over `U` at `i` is the
subgroup `Λ_i(U) = p_i(S_U)` of `A i`. It grows with `U`, and it is normal in `A i` when `p_i` is
surjective. -/

@[expose] public section

namespace Erdos1162

open Subgroup

variable {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]

/-- The coordinate projection `p_i : S →* A i` of a subgroup `S` of the product `∏ i, A i`: the
restriction to `S` of the evaluation at `i`. -/
def coordinateProjection (S : Subgroup (∀ i, A i)) (i : ι) : S →* A i :=
  (Pi.evalMonoidHom A i).comp S.subtype

/-- The coordinate projection at `i` sends an element of `S` to its coordinate at `i`. -/
@[simp]
theorem coordinateProjection_apply (S : Subgroup (∀ i, A i)) (i : ι) (s : S) :
    coordinateProjection S i s = (s : ∀ i, A i) i :=
  rfl

/-- A subgroup of a product is subdirect when all of its coordinate projections are
surjective. -/
def IsSubdirect (S : Subgroup (∀ i, A i)) : Prop :=
  ∀ i, Function.Surjective (coordinateProjection S i)

/-- The subgroup `S_U` of the elements of `S` supported on `U`: the intersection of the kernels
of the coordinate projections at the indices outside `U`. -/
def supportedSubgroup (S : Subgroup (∀ i, A i)) (U : Set ι) : Subgroup S :=
  ⨅ (j) (_ : j ∉ U), (coordinateProjection S j).ker

/-- An element of `S` lies in `S_U` exactly when its coordinates outside `U` are trivial. -/
theorem mem_supportedSubgroup {S : Subgroup (∀ i, A i)} {U : Set ι} {s : S} :
    s ∈ supportedSubgroup S U ↔ ∀ j ∉ U, (s : ∀ i, A i) j = 1 := by
  simp [supportedSubgroup]

/-- The subgroup `S_U` of the elements supported on `U` is normal in `S`. -/
instance supportedSubgroup_normal (S : Subgroup (∀ i, A i)) (U : Set ι) :
    (supportedSubgroup S U).Normal :=
  normal_iInf_normal fun _ => normal_iInf_normal fun _ => inferInstance

/-- The subgroup `S_U` grows with `U`. -/
theorem supportedSubgroup_mono (S : Subgroup (∀ i, A i)) : Monotone (supportedSubgroup S) :=
  fun _ _ hU _ hs => mem_supportedSubgroup.mpr fun j hj =>
    mem_supportedSubgroup.mp hs j fun hjU => hj (hU hjU)

/-- The image `Λ_i(U) = p_i(S_U)` over `U` at `i`: the coordinates at `i` of the elements of `S`
supported on `U`. -/
def imageOver (S : Subgroup (∀ i, A i)) (i : ι) (U : Set ι) : Subgroup (A i) :=
  (supportedSubgroup S U).map (coordinateProjection S i)

/-- An element `x` of `A i` lies in the image `Λ_i(U)` exactly when some element of `S` has
coordinate `x` at `i` and trivial coordinates outside `U`. -/
theorem mem_imageOver {S : Subgroup (∀ i, A i)} {i : ι} {U : Set ι} {x : A i} :
    x ∈ imageOver S i U ↔ ∃ s ∈ S, s i = x ∧ ∀ j ∉ U, s j = 1 := by
  simp only [imageOver, mem_map, mem_supportedSubgroup, coordinateProjection_apply]
  constructor
  · rintro ⟨⟨s, hs⟩, hU, rfl⟩
    exact ⟨s, hs, rfl, hU⟩
  · rintro ⟨s, hs, rfl, hU⟩
    exact ⟨⟨s, hs⟩, hU, rfl⟩

/-- The image `Λ_i(U)` grows with `U`. -/
theorem imageOver_mono (S : Subgroup (∀ i, A i)) (i : ι) : Monotone (imageOver S i) :=
  fun _ _ hU => map_mono (supportedSubgroup_mono S hU)

/-- When the coordinate projection at `i` is surjective, the image `Λ_i(U)` is normal in
`A i`. -/
theorem imageOver_normal {S : Subgroup (∀ i, A i)} {i : ι}
    (hS : Function.Surjective (coordinateProjection S i)) (U : Set ι) :
    (imageOver S i U).Normal :=
  (supportedSubgroup_normal S U).map _ hS

end Erdos1162
