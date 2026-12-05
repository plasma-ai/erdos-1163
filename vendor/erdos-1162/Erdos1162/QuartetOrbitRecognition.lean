module

public import Erdos1162.BlockTransport
public import Erdos1162.NumberedGroup
public import Erdos1162.FourQuartetDeletion
public import Erdos1162.SixQuartetMarkedComparison
public import Erdos1162.ThreeQuartetDeletion

/-!
# Recognition of marked quartet orbits

Any labelling of an orbit of `H` realizes its permutation image as an induced local action
(`induced_labelled_actual_orbit`). Hence a transitive marked action of `H`, or an orbit of `H`
itself, with a minimal block of size four and three, four or six blocks gives
`HasThreeQuartetOrbit H`, `HasFourQuartetOrbit H` or `HasSixQuartetOrbit H`
(`has_quartet_orbit_of_induced_minimal_block`, `has_quartet_orbit_of_actual_minimal_block`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- Any specified labelling of a physical orbit realizes its exact
permutation image as an induced local action. -/
theorem induced_labelled_actual_orbit {n w : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (e : orbit H x ≃ Fin w) :
    InducesLocalAction H (e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x)))
      (numberedGroup H e) := by
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  let ρ := numberedPermHom H e
  have h (g : H) (i : Fin w) : g.val (u i) = u (ρ g i) := by
    change (g • e.symm i).val = (e.symm (ρ g i)).val
    have h' := numberedPermHom_apply (e := e) g (e.symm i)
    rw [e.apply_symm_apply] at h'
    simpa only [e.symm_apply_apply] using
      congrArg (fun j : Fin w => (e.symm j).val) h'.symm
  constructor
  · intro g hg
    exact ⟨ρ.rangeRestrict ⟨g,hg⟩,h ⟨g,hg⟩⟩
  · intro l
    obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective l
    exact ⟨g.val,g.property,h g⟩

/-- Recognize a marked literal quartet orbit from its original minimal block. -/
theorem has_quartet_orbit_of_induced_minimal_block {n w : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))}
    [ht : IsPretransitive U (Fin w)] (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U)
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hr : Nat.card B = 4)
    (hs : Nat.card (blockSystem U B) = 3 ∨ Nat.card (blockSystem U B) = 4 ∨
      Nat.card (blockSystem U B) = 6) :
    HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  have hdeg : 4 * Nat.card (blockSystem U B) = w := by
    simpa only [Nat.card_fin, hr] using hB.card_mul_card_blockSystem
  rcases hs with hs | hs | hs
  · have hw : w = 12 := by omega
    subst w
    exact Or.inl ⟨U, ⟨ht,x,B,hB,hr,hs⟩,u,hu⟩
  · have hw : w = 16 := by omega
    subst w
    exact Or.inr (Or.inl ⟨U, ⟨ht,x,B,hB,hr,hs⟩,u,hu⟩)
  · have hw : w = 24 := by omega
    subst w
    exact Or.inr (Or.inr ⟨U, ⟨ht,x,B,hB,hr,hs⟩,u,hu⟩)

/-- A minimal block on an actual physical orbit recognizes the corresponding
quartet family after transporting its chart to the literal action image. -/
theorem has_quartet_orbit_of_actual_minimal_block {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (x : Fin n) {y : orbit H x} {B : Set (orbit H x)} (hB : IsMinimalBlock H y B)
    (hr : Nat.card B = 4)
    (hs : Nat.card (blockSystem H B) = 3 ∨ Nat.card (blockSystem H B) = 4 ∨
      Nat.card (blockSystem H B) = 6) :
    HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  let e := Finite.equivFin (orbit H x)
  let f := toNumberedGroup H e
  have hf : Function.Surjective f := toNumberedGroup_surjective
  have he (g : H) (z : orbit H x) : e (g • z) = f g • e z :=
    (toNumberedGroup_smul (e := e) g z).symm
  have hB' : IsMinimalBlock (numberedGroup H e) (e y) (e '' B) :=
    (isMinimalBlock_image_iff he hf).mpr hB
  have hr' : Nat.card (e '' B) = 4 := by
    rw [Nat.card_coe_set_eq, Set.ncard_image_of_injective _ e.injective, ← Nat.card_coe_set_eq, hr]
  have hs' := card_blockSystem_image he hf B
  exact has_quartet_orbit_of_induced_minimal_block _ (induced_labelled_actual_orbit H x e)
    hB' hr' (hs' ▸ hs)

/-- info: 'Erdos1162.has_quartet_orbit_of_induced_minimal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms has_quartet_orbit_of_induced_minimal_block

/-- info: 'Erdos1162.has_quartet_orbit_of_actual_minimal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms has_quartet_orbit_of_actual_minimal_block

end Erdos1162
