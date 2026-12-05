module

public import Erdos1162.OddPositiveMarkerPackets
public import Erdos1162.OddTwoFixedPointsRow
public import Erdos1162.OddNonbinaryFixedPointRow

/-!
# Odd forward bound for positive marker defect

Proves monotonicity and closure under unions of `OddFamilyPolynomialForwardBound`
(`OddFamilyPolynomialForwardBound.mono`, `OddFamilyPolynomialForwardBound.union`). Assuming
`EvenRemainderHasPolynomialForwardBounds`, `odd_positive_marker_defect_polynomial` gives every odd
polynomial forward bound for subgroups with positive native marker defect: fixed-point-free groups
use all marked triples, while the two fixed-point cases use predecessors.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem OddFamilyPolynomialForwardBound.mono
    {P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hQ : OddFamilyPolynomialForwardBound Q)
    (h : ∀ n, Odd n → ∀ H, P n H → Q n H) : OddFamilyPolynomialForwardBound P := by
  intro k
  obtain ⟨C,hC,hQ⟩ := hQ k
  refine ⟨C,hC,?_⟩
  filter_upwards [hQ] with n hQ
  intro hn
  exact (familyRatio_mono n (h n hn)).trans (hQ hn)

theorem OddFamilyPolynomialForwardBound.union
    {P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hP : OddFamilyPolynomialForwardBound P) (hQ : OddFamilyPolynomialForwardBound Q) :
    OddFamilyPolynomialForwardBound (fun n H => P n H ∨ Q n H) := by
  intro k
  obtain ⟨A,hA,ha⟩ := hP k
  obtain ⟨B,hB,hb⟩ := hQ k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  intro hn
  rw [← familyRatio_split n (fun H => P n H ∨ Q n H) (P n)]
  let d : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1 + ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  calc
    _ ≤ subgroupFamilyRatio n (P n) + subgroupFamilyRatio n (Q n) :=
      add_le_add (familyRatio_mono n (fun _ h => h.2))
        (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
    _ ≤ A/d*S+B/d*S := add_le_add (ha hn) (hb hn)
    _ = (A+B)/d*S := by rw [add_div,add_mul]

private theorem singletonOrbitCount_le_one_of_no_two_fixedPoints {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (h : ¬ HasTwoCommonFixedPoints H) :
    actualOrbitCount H 1 ≤ 1 := by
  classical
  let A := {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1}
  have hpoint (o : A) : ∀ g : H, g.val o.val.out = o.val.out := by
    have hcard : Nat.card (orbit H o.val.out) = 1 := by
      rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
      exact o.property
    let : Fintype (orbit H o.val.out) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hcard
    exact mem_fixedPoints.mp (mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard)
  change Nat.card A ≤ 1
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun a b => ?_⟩
  by_contra! hab
  have hne : a.val.out ≠ b.val.out := by
    intro he
    apply hab
    apply Subtype.ext
    exact (Quotient.out_eq' a.val).symm.trans
      ((congrArg (fun x : Fin n => (Quotient.mk'' x : orbitRel.Quotient H (Fin n))) he).trans
        (Quotient.out_eq' b.val))
  exact h ⟨a.val.out,b.val.out,hne,hpoint a,hpoint b⟩

private theorem not_binary_of_actualOrbitCount_three_pos {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (h : 0 < actualOrbitCount H 3) : ¬ IsPGroup 2 H := by
  intro h2
  let A := {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 3}
  have hA : Nonempty A := (Nat.card_pos_iff.mp (show 0 < Nat.card A from h)).1
  obtain ⟨o⟩ := hA
  let x := o.val.out
  obtain ⟨e,he⟩ := h2.card_orbit x
  have hx : Nat.card (orbit H x) = 3 := by
    rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
    exact o.property
  rw [hx] at he
  cases e with
  | zero => simp at he
  | succ e => rw [pow_succ] at he; omega

/-- Positive odd marker defect has a polynomial forward bound. Fixed-point-free
groups use all marked triples, while the two fixed-point cases use predecessors. -/
theorem odd_positive_marker_defect_polynomial (hEven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasNativePositiveMarkerDefect H) := by
  apply (odd_positive_marker_without_fixed_points_polynomial.union
    (odd_two_fixed_points_polynomial.union (odd_nonbinary_fixed_point_polynomial hEven))).mono
  intro n hn H hH
  by_cases hf : HasCommonFixedPoint H
  · apply Or.inr
    by_cases h2 : HasTwoCommonFixedPoints H
    · exact Or.inl h2
    · apply Or.inr
      refine ⟨hf,not_binary_of_actualOrbitCount_three_pos H ?_⟩
      have h1 := singletonOrbitCount_le_one_of_no_two_fixedPoints H h2
      have hn' : n%2 = 1 := by obtain ⟨_,h⟩ := hn; omega
      have hnum := hH.2
      rw [hn'] at hnum
      omega
  · exact Or.inl ⟨hH,hf⟩

end Erdos1162

/-- info: 'Erdos1162.odd_positive_marker_defect_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_positive_marker_defect_polynomial
