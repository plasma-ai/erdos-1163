module

public import Erdos1162.OddBlockComparator
public import Erdos1162.OddMarkerFrontier
public import Erdos1162.BoundedPrimitivePredecessor

/-!
# Odd frontier after bounded two-label comparators

Defines `HasBoundedTwoLabelComparator W`: the subgroup induces, on a marked support of size below
`W`, an action with a two-label comparator. `odd_bounded_two_label_comparator_polynomial` gives
every odd polynomial forward bound for this family. Assuming
`EvenRemainderHasPolynomialForwardBounds`, `odd_outside_marker_of_comparator_residue` reduces the
odd bound for `OutsideNativeOddMarkerFrontier W` to subgroups with neither a bounded nonabelian
primitive action nor a bounded two-label comparator.
-/

public section

open Equiv Filter

namespace Erdos1162

/-- A finite menu of literal actions, with no restriction on the complementary labels. -/
def HasBoundedTwoLabelComparator (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : Fin W, ∃ U : Subgroup (Perm (Fin w.val)), HasTwoLabelComparator U ∧
    ∃ u, InducesLocalAction H u U

theorem odd_bounded_two_label_comparator_polynomial (W : ℕ) :
    OddFamilyPolynomialForwardBound (fun _ => HasBoundedTwoLabelComparator W) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasTwoLabelComparator U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : OddFamilyPolynomialForwardBound (P t) := by
    obtain ⟨v,hv,C,D,d,h⟩ := t.2.property
    exact odd_short_comparator_polynomial hv _ C h
  have hmenu (s : Finset T) : OddFamilyPolynomialForwardBound
      (fun n H => ∃ t ∈ s, P t n H) := by
    induction s using Finset.induction_on with
    | empty => exact odd_two_fixed_points_polynomial.mono (by simp)
    | @insert t s ht ih =>
      apply ((hrow t).union ih).mono
      rintro n _ H ⟨a,ha,h⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,h⟩
  let : Fintype T := Fintype.ofFinite _
  apply (hmenu Finset.univ).mono
  rintro n _ H ⟨w,U,hU,u,hu⟩
  exact ⟨⟨w,U,hU⟩,Finset.mem_univ _,u,hu⟩

/-- It remains to count outside-marker actions admitting neither bounded comparison. -/
theorem odd_outside_marker_of_comparator_residue (W : ℕ)
    (hEven : EvenRemainderHasPolynomialForwardBounds)
    (hrest : OddFamilyPolynomialForwardBound (fun n H => OutsideNativeOddMarkerFrontier W n H ∧
      ¬ HasBoundedNonabelianPrimitiveAction W H ∧ ¬ HasBoundedTwoLabelComparator W H)) :
    OddFamilyPolynomialForwardBound (OutsideNativeOddMarkerFrontier W) := by
  have hprim : OddFamilyPolynomialForwardBound (fun _ => HasBoundedNonabelianPrimitiveAction W) := by
    intro k
    obtain ⟨C,hC,h⟩ := bounded_nonabelian_primitive_forward_row W k hEven
    exact ⟨C,hC,h.mono fun _ hn _ => hn⟩
  apply (hprim.union ((odd_bounded_two_label_comparator_polynomial W).union hrest)).mono
  intro n _ H h
  by_cases hp : HasBoundedNonabelianPrimitiveAction W H
  · exact Or.inl hp
  by_cases hc : HasBoundedTwoLabelComparator W H
  · exact Or.inr (Or.inl hc)
  exact Or.inr (Or.inr ⟨h,hp,hc⟩)

end Erdos1162

/-- info: 'Erdos1162.odd_outside_marker_of_comparator_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_outside_marker_of_comparator_residue
