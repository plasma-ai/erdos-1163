module

public import Erdos1162.SixTernaryAxisAssembly
public import Erdos1162.TwoTripleInvariantLine
import all Erdos1162.CyclicOrbitDeletion

/-!
# Even forward bound for six points in two triples

`HasOriginalTwoTripleSixAction` says that a subgroup induces on a marked six-point orbit a
transitive action with two minimal blocks of three points. Each such local group satisfies the even
polynomial forward bound unconditionally (`fixed_two_triple_six_even_polynomial`), and summing over
the finitely many local groups gives `two_triple_six_even_polynomial`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The action on the marked six-point orbit has two original blocks of
three points each. -/
def HasOriginalTwoTripleSixAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 6)), ∃ hU : IsPretransitive U (Fin 6),
    letI := hU
    (∃ (x : Fin 6) (B : Set (Fin 6)),
      IsMinimalBlock U x B ∧ Nat.card B = 3 ∧ Nat.card (blockSystem U B) = 2) ∧
      ∃ u, InducesLocalAction H u U

/-- The marked action with two minimal triples has an unconditional even
forward bound. -/
theorem fixed_two_triple_six_even_polynomial
    (U : Subgroup (Perm (Fin 6))) [IsPretransitive U (Fin 6)]
    {x : Fin 6} {D : Set (Fin 6)} (hD : IsMinimalBlock U x D)
    (hf : Nat.card D = 3) (ht : Nat.card (blockSystem U D) = 2) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let B := hD.twoTripleWreathChart hf ht
  apply six_even_polynomial_of_signed_ternary_chart U
    B.signed.rangeRestrict B.signed.rangeRestrict_surjective
    B.signedRangePermutation B.signedRangePermutation_injective B.signed_range_card_le_eight
    B.signed_range_pow_four B.rotations (MonoidHom.ker_rangeRestrict B.signed)
    B.rotations_card B.rotations_exp_three
  · intro h9
    exact ⟨B.centralizer_rotations_le h9,B.exists_separating_rotation_character⟩
  · intro L hNormal hL h3
    let : L.Normal := hNormal
    exact ⟨B.card_signed_range_le_four_of_invariant_line L hL h3,
      B.signed_range_square_eq_one_of_invariant_line L hL h3,
      B.exists_inverting_element_of_invariant_line L hL h3⟩

/-- Sum the unconditional even rows over the finite menu of literal
two-triple local groups. -/
theorem two_triple_six_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalTwoTripleSixAction H) := by
  let P (U : Subgroup (Perm (Fin 6))) : Prop :=
    ∃ hU : IsPretransitive U (Fin 6),
      letI := hU
      ∃ (x : Fin 6) (B : Set (Fin 6)),
        IsMinimalBlock U x B ∧ Nat.card B = 3 ∧ Nat.card (blockSystem U B) = 2
  let T := {U : Subgroup (Perm (Fin 6)) // P U}
  have hrows := even_family_polynomial_exists_finite
    (fun t : T => fun _ H => ∃ u, InducesLocalAction H u t.val)
    (fun t => by
      obtain ⟨hU,x,D,hD,hf,ht⟩ := t.property
      let : IsPretransitive t.val (Fin 6) := hU
      exact fixed_two_triple_six_even_polynomial t.val hD hf ht)
  apply hrows.mono
  intro n _ H h
  obtain ⟨U,hU,⟨x,D,hD,hf,ht⟩,u,hu⟩ := h
  exact ⟨⟨U,hU,x,D,hD,hf,ht⟩,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.two_triple_six_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.two_triple_six_even_polynomial
