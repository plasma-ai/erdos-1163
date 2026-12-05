module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Labelled block lifts in the symmetric group

`labelledPermHom` lets independent block permutations act on a labelled disjoint union, and for a
group transitive on every block the orbits recover the blocks (`mem_orbit_labelledBlock_iff`).
`realizeBlockLift` builds a subgroup of `Perm Ω` as the image of the full preimage of a subgroup `U`
of a product of quotients. It is injective in `U` (`realizeBlockLift_injective`), has the order of
that preimage (`card_realizeBlockLift`), and with full projections and transitive block groups has
exactly the given blocks as orbits (`mem_orbit_realizeBlockLift_iff`).
-/

@[expose] public section

namespace Erdos1162

variable {ι Ω : Type*} {τ : ι → Type*}

/-- Independent permutations of the blocks act on the labelled point set. -/
def labelledPermHom (label : Sigma τ ≃ Ω) : (∀ i, Equiv.Perm (τ i)) →* Equiv.Perm Ω :=
  label.permCongrHom.toMonoidHom.comp (Equiv.Perm.sigmaCongrRightHom τ)

theorem labelledPermHom_injective (label : Sigma τ ≃ Ω) :
    Function.Injective (labelledPermHom label) :=
  label.permCongrHom.injective.comp Equiv.Perm.sigmaCongrRightHom_injective

@[simp] theorem labelledPermHom_apply_block (label : Sigma τ ≃ Ω)
    (g : ∀ i, Equiv.Perm (τ i)) (i : ι) (x : τ i) :
    labelledPermHom label g (label ⟨i, x⟩) = label ⟨i, g i x⟩ := by
  change label ((Equiv.sigmaCongrRight g) (label.symm (label ⟨i, x⟩))) = _
  rw [label.symm_apply_apply]
  rfl

/-- Transitivity on each block makes the block index recoverable from the actual subgroup. -/
theorem mem_orbit_labelledBlock_iff (label : Sigma τ ≃ Ω)
    (H : Subgroup (∀ i, Equiv.Perm (τ i)))
    (htrans : ∀ i (x y : τ i), ∃ g : H, (g.1 i) x = y) (x y : Ω) :
    y ∈ MulAction.orbit (H.map (labelledPermHom label)) x ↔ (label.symm x).1 = (label.symm y).1 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := label.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := label.surjective y
  rw [label.symm_apply_apply, label.symm_apply_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨_, g, hg, rfl⟩, h⟩
    change labelledPermHom label g (label ⟨i, a⟩) = label ⟨j, b⟩ at h
    rw [labelledPermHom_apply_block] at h
    have hij := congrArg (fun z : Sigma τ => z.1) (label.injective h)
    exact hij
  · intro h
    change i = j at h
    subst j
    obtain ⟨g, hg⟩ := htrans i a b
    refine ⟨⟨_, g.1, g.2, rfl⟩, ?_⟩
    change labelledPermHom label g.1 (label ⟨i, a⟩) = label ⟨i, b⟩
    rw [labelledPermHom_apply_block, hg]

variable {G B : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (B i)]

/-- Apply the given local homomorphisms in their respective blocks. -/
def blockMap (q : ∀ i, G i →* B i) : (∀ i, G i) →* ∀ i, B i where
  toFun g i := q i (g i)
  map_one' := funext fun i => (q i).map_one
  map_mul' g h := funext fun i => (q i).map_mul (g i) (h i)

/-- If a subspace projects fully to a quotient block, its full preimage
projects fully to the original group on that block. -/
theorem full_projection_comap_piMap (q : ∀ i, G i →* B i) (hq : ∀ i, Function.Surjective (q i))
    (U : Subgroup (∀ i, B i)) (i : ι)
    (hfull : Function.Surjective (fun u : U => u.1 i)) :
    Function.Surjective (fun g : U.comap (blockMap q) => g.1 i) := by
  classical
  intro x
  obtain ⟨u, hu⟩ := hfull (q i x)
  obtain ⟨g, hg⟩ : ∃ g : ∀ j, G j, Pi.map (fun j => ⇑(q j)) g = u.1 :=
    Function.Surjective.piMap hq u.1
  have h : blockMap q (Function.update g i x) = u.1 := by
    funext j
    by_cases hj : j = i
    · subst j
      change q i (Function.update g i x i) = _
      simpa using hu.symm
    · change q j (Function.update g i x j) = _
      rw [Function.update_of_ne hj]
      exact congrFun hg j
  exact ⟨⟨Function.update g i x, show blockMap q _ ∈ U by rw [h]; exact u.2⟩,
    by change Function.update g i x i = x; rw [Function.update_self]⟩

variable (P : ∀ i, Subgroup (Equiv.Perm (τ i)))

/-- Construct the actual subgroup on a labelled disjoint union as the image of
the full preimage of a quotient subgroup. -/
def realizeBlockLift (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i) (U : Subgroup (∀ i, B i)) :
    Subgroup (Equiv.Perm Ω) :=
  (U.comap (blockMap q)).map
    ((labelledPermHom label).comp (blockMap fun i => (P i).subtype))

private theorem blockSubtype_injective :
    Function.Injective (blockMap fun i => (P i).subtype) :=
  Function.Injective.piMap fun i => (P i).subtype_injective

/-- Distinct subspaces yield distinct labelled subgroups for the same orbit data. -/
theorem realizeBlockLift_injective (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i)
    (hq : ∀ i, Function.Surjective (q i)) :
    Function.Injective (realizeBlockLift P label q) := by
  intro U V h
  apply Subgroup.comap_injective (f := blockMap q) (Function.Surjective.piMap hq)
  exact Subgroup.map_injective (f := (labelledPermHom label).comp (blockMap fun i => (P i).subtype))
    ((labelledPermHom_injective label).comp (blockSubtype_injective P)) h

/-- The order of the labelled subgroup equals that of the lift in the product group. -/
theorem card_realizeBlockLift (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i)
    (U : Subgroup (∀ i, B i)) :
    Nat.card (realizeBlockLift P label q U) = Nat.card (U.comap (blockMap q)) :=
  Subgroup.card_map_of_injective ((labelledPermHom_injective label).comp (blockSubtype_injective P))

/-- Full quotient projections ensure that each specified transitive block
really is an orbit of the subgroup in the labelled symmetric group. -/
theorem mem_orbit_realizeBlockLift_iff (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i)
    (hq : ∀ i, Function.Surjective (q i)) (U : Subgroup (∀ i, B i))
    (hfull : ∀ i, Function.Surjective (fun u : U => u.1 i))
    (htrans : ∀ i (a b : τ i), ∃ g : P i, g.1 a = b) (x y : Ω) :
    y ∈ MulAction.orbit (realizeBlockLift P label q U) x ↔ (label.symm x).1 = (label.symm y).1 := by
  unfold realizeBlockLift
  rw [← Subgroup.map_map]
  apply mem_orbit_labelledBlock_iff
  intro i a b
  obtain ⟨g, hg⟩ := htrans i a b
  obtain ⟨h, hh⟩ := full_projection_comap_piMap q hq U i (hfull i) g
  refine ⟨⟨_, h.1, h.2, rfl⟩, ?_⟩
  change (h.1 i).1 a = b
  change h.1 i = g at hh
  rw [hh, hg]

end Erdos1162
