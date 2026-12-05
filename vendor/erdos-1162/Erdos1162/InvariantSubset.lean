module

public import Erdos1162.InducedGroup
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Restriction to an invariant subset

An invariant subset of an action of `G` on `X` is a `SubMulAction G X`; its complement `Yᶜ` is
again invariant, and `G` acts on both by restriction. Restriction to `Y` is the action homomorphism
`r_Y : G →* Sym(Y)`, whose image is the induced group `G_Y = inducedGroup G Y`, reached from `G`
through the surjection `π_Y = toInducedGroup G Y`; it is finite when `G` or `Y` is. Its kernel
`K_Y = restrictionKernel G Y` is the normal subgroup of elements fixing every point of `Y`; it acts
on `Yᶜ` by restriction, and faithfully when `G` acts faithfully on `X`. The first isomorphism
theorem gives `G / K_Y ≃* G_Y`.

An intransitive action has an invariant subset `Y` with `Y` and `Yᶜ` nonempty, and for finite `X`
the sizes satisfy `|Y| + |Yᶜ| = |X|`, so both are smaller than `|X|` when both are nonempty.
-/

@[expose] public section

open MulAction

namespace Erdos1162

section Kernel

variable (G Y : Type*) [Group G] [MulAction G Y]

/-- The group induced by a finite group is finite. -/
instance finite_inducedGroup [Finite G] : Finite (inducedGroup G Y) :=
  Finite.of_surjective _ toInducedGroup_surjective

/-- The kernel `K_Y` of the action of `G` on `Y`: the kernel of the action homomorphism onto the
induced group, the subgroup of elements of `G` fixing every point of `Y`. -/
def restrictionKernel : Subgroup G :=
  (toInducedGroup G Y).ker

/-- The kernel of the action on `Y` is a normal subgroup. -/
instance normal_restrictionKernel : (restrictionKernel G Y).Normal :=
  MonoidHom.normal_ker _

variable {G Y}

/-- An element lies in the kernel of the action on `Y` exactly when it fixes every point of `Y`. -/
theorem mem_restrictionKernel {g : G} : g ∈ restrictionKernel G Y ↔ ∀ y : Y, g • y = y := by
  rw [restrictionKernel, MonoidHom.mem_ker, Subtype.ext_iff, Equiv.Perm.ext_iff]
  rfl

/-- An element of the kernel of the action on `Y` fixes every point of `Y`. -/
theorem smul_eq_of_mem_restrictionKernel {g : G} (hg : g ∈ restrictionKernel G Y) (y : Y) :
    g • y = y :=
  mem_restrictionKernel.mp hg y

variable (G Y)

/-- The first isomorphism theorem for the action on `Y`: `G / K_Y ≃* G_Y`, sending the coset of
`g` to the permutation `π_Y(g)` that `g` induces on `Y`. -/
noncomputable def quotientRestrictionKernelEquiv : G ⧸ restrictionKernel G Y ≃* inducedGroup G Y :=
  QuotientGroup.quotientKerEquivOfSurjective (toInducedGroup G Y) toInducedGroup_surjective

variable {G Y}

/-- The isomorphism `G / K_Y ≃* G_Y` sends the coset of `g` to `π_Y(g)`. -/
@[simp]
theorem quotientRestrictionKernelEquiv_mk (g : G) :
    quotientRestrictionKernelEquiv G Y (g : G ⧸ restrictionKernel G Y) = toInducedGroup G Y g :=
  rfl

end Kernel

variable {G X : Type*} [Group G] [MulAction G X]

/-- The permutation `π_Y(g)` induced on an invariant subset `Y` sends `y`, as a point of `X`, to
`g • y`. -/
@[simp]
theorem val_toInducedGroup_apply (Y : SubMulAction G X) (g : G) (y : Y) :
    (((toInducedGroup G Y g : Equiv.Perm Y) y : Y) : X) = g • (y : X) :=
  rfl

/-- An element of the kernel `K_Y` fixes every point of the invariant subset `Y`, as a point of
`X`. -/
theorem smul_val_eq_of_mem_restrictionKernel {Y : SubMulAction G X} {g : G}
    (hg : g ∈ restrictionKernel G Y) (y : Y) : g • (y : X) = y :=
  congrArg Subtype.val (smul_eq_of_mem_restrictionKernel hg y)

/-- The kernel `K_Y` acts on the complement `Yᶜ` by restriction: the image of `x` under `k`, as a
point of `X`, is `k • x`. -/
@[simp]
theorem val_restrictionKernel_smul (Y : SubMulAction G X) (k : restrictionKernel G Y)
    (x : ↥Yᶜ) : ((k • x : ↥Yᶜ) : X) = (k : G) • (x : X) :=
  rfl

/-- If `G` acts faithfully on `X`, the kernel `K_Y` of the action on an invariant subset `Y` acts
faithfully on the complement `Yᶜ`. -/
instance faithfulSMul_restrictionKernel [FaithfulSMul G X] (Y : SubMulAction G X) :
    FaithfulSMul (restrictionKernel G Y) ↥Yᶜ where
  eq_of_smul_eq_smul {k₁ k₂} h := by
    refine Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul fun x : X => ?_)
    by_cases hx : x ∈ Y
    · rw [smul_val_eq_of_mem_restrictionKernel k₁.2 ⟨x, hx⟩,
        smul_val_eq_of_mem_restrictionKernel k₂.2 ⟨x, hx⟩]
    · exact congrArg Subtype.val (h ⟨x, hx⟩)

/-- An intransitive action has an invariant subset `Y` such that both `Y` and its complement `Yᶜ`
are nonempty: the orbit of a point not carried to some other point. -/
theorem exists_subMulAction_of_not_isPretransitive (h : ¬IsPretransitive G X) :
    ∃ Y : SubMulAction G X, Nonempty Y ∧ Nonempty ↥Yᶜ := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : X, ∀ g : G, g • x ≠ y := by
    by_contra! h'
    exact h ⟨fun x y => h' x y⟩
  let Y : SubMulAction G X := ⟨orbit G x, fun g z hz => by
    obtain ⟨g', rfl⟩ := hz
    exact ⟨g * g', mul_smul g g' x⟩⟩
  refine ⟨Y, ⟨⟨x, mem_orbit_self x⟩⟩, ⟨⟨y, ?_⟩⟩⟩
  rintro ⟨g, hg⟩
  exact hxy g hg

variable [Finite X]

/-- For an invariant subset `Y` of a finite set `X`, `|Y| + |Yᶜ| = |X|`. -/
theorem card_add_card_compl (Y : SubMulAction G X) : Nat.card Y + Nat.card ↥Yᶜ = Nat.card X :=
  Set.ncard_add_ncard_compl (Y : Set X)

/-- For an invariant subset `Y` of a finite set `X` with nonempty complement, `|Y| < |X|`. -/
theorem card_lt_card_of_nonempty_compl (Y : SubMulAction G X) [Nonempty ↥Yᶜ] :
    Nat.card Y < Nat.card X := by
  rw [← card_add_card_compl Y]
  have := Nat.card_pos (α := ↥Yᶜ)
  omega

/-- For a nonempty invariant subset `Y` of a finite set `X`, `|Yᶜ| < |X|`. -/
theorem card_compl_lt_card_of_nonempty (Y : SubMulAction G X) [Nonempty Y] :
    Nat.card ↥Yᶜ < Nat.card X := by
  rw [← card_add_card_compl Y]
  have := Nat.card_pos (α := Y)
  omega

end Erdos1162
