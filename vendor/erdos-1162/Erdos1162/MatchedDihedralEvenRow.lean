module

public import Erdos1162.ExactAxisColdHot
public import Erdos1162.MatchedDihedralColdCount
import all Erdos1162.CyclicOrbitDeletion
import Mathlib.Tactic.Positivity

/-!
# Even polynomial bounds for matched dihedral axes

Defines `HasMatchedDihedralAxisEight`: the subgroup induces an eight-point action whose quotient by
the local kernel is isomorphic to `matchedDihedral`. For a fixed eight-point `U` and normal `N` with
`U ⧸ N ≃ matchedDihedral`, `matched_dihedral_exact_axis_even_polynomial` gives every even polynomial
forward bound from the cold epimorphism count, and summing over the finite list of local axes gives
`matched_dihedral_axis_eight_even_polynomial` for the whole family.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv

namespace Erdos1162

/-- The exact quotient of a marked eight-point orbit has two dihedral
quartet actions that agree on pair exchange. -/
def HasMatchedDihedralAxisEight {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n), InducesLocalAction H u U ∧
    ∃ N : {N : Subgroup U // N.Normal}, localKernel H u U = N.val ∧
      (letI := N.property; Nonempty ((U ⧸ N.val) ≃* matchedDihedral))

/-- Keep the actual orbit and normal denominator while replacing its
exterior epimorphism target by the matching-exchange model. -/
theorem matched_dihedral_exact_axis_even_polynomial
    (U : Subgroup (Perm (Fin 8))) (N : Subgroup U) [N.Normal]
    (e : (U ⧸ N) ≃* matchedDihedral) :
    EvenFamilyPolynomialForwardBound (fun _ H =>
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N) := by
  apply exact_axis_even_polynomial_of_cold_epimorphisms U N
    (Nat.card matchedDihedral : ℝ) (by positivity)
  intro b J hJ
  let : Finite {f : J →* matchedDihedral // Function.Surjective f} :=
    Finite.of_injective (fun f : {f : J →* matchedDihedral // Function.Surjective f} =>
      (f.val : ↥J → matchedDihedral)) (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  let transport (f : {f : J →* U ⧸ N // Function.Surjective f}) :
      {f : J →* matchedDihedral // Function.Surjective f} :=
    ⟨e.toMonoidHom.comp f.val,e.surjective.comp f.property⟩
  have hi : Function.Injective transport := by
    intro f g he
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact e.injective (DFunLike.congr_fun (congrArg Subtype.val he) x)
  have hc := Nat.card_le_card_of_injective transport hi
  exact (by exact_mod_cast hc : (Nat.card {f : J →* U ⧸ N // Function.Surjective f} : ℝ) ≤
    Nat.card {f : J →* matchedDihedral // Function.Surjective f}).trans
      (card_matched_dihedral_epi_le_of_cold J hJ)

/-- The fixed-width count applies to all marked matching-exchange axes
by summing over the finite local-axis list. -/
theorem matched_dihedral_axis_eight_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasMatchedDihedralAxisEight H) := by
  let T := Σ U : Subgroup (Perm (Fin 8)),
    {N : {N : Subgroup U // N.Normal} // letI := N.property; Nonempty ((U ⧸ N.val) ≃* matchedDihedral)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
    ∃ u, InducesLocalAction H u t.1 ∧ localKernel H u t.1 = t.2.val.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) := by
    let := t.2.val.property
    exact matched_dihedral_exact_axis_even_polynomial t.1 t.2.val.val (Classical.choice t.2.property)
  apply (even_family_polynomial_exists_finite P hrow).mono
  rintro n _ H ⟨U,u,hu,N,hN,hc⟩
  exact ⟨⟨U,⟨N,hc⟩⟩,u,hu,hN⟩

/-- info: 'Erdos1162.matched_dihedral_axis_eight_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matched_dihedral_axis_eight_even_polynomial

end Erdos1162
