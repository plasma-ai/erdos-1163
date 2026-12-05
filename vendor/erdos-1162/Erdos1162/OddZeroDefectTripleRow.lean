module

public import Erdos1162.OddZeroDefectPairTarget
public import Erdos1162.OddTripleBinaryCompression
import all Erdos1162.EvenNativeFrontierPredicates

/-!
# Triple sector of odd zero-defect binary errors

`card_native_odd_zeroDefect_triple_le` bounds the odd zero-defect binary errors of degree `b+3` with
a three-point orbit by `(b+3)(b+2)(b+1)` times the bounded binary errors of degree `b+2`, marking
only the ordered support of the full triple and counting from its sign pair. Assuming the even
forward bound for `NativeBoundedBinaryError W`, `native_odd_zeroDefect_triple_polynomial` handles
this sector and `native_odd_zeroDefect_binary_polynomial` gives every odd polynomial forward bound
for all of `IsNativeOddZeroDefectBinaryError W`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem exists_singleTripleCover {b W : ℕ} (H : Subgroup (Perm (Fin (b+3))))
    (hodd : Odd (b+3)) (hH : IsNativeOddZeroDefectBinaryError W H) (hthree : 0 < actualOrbitCount H 3) :
    HasFullSingleTripleComparison b (fun K => NativeBoundedBinaryError W K) H := by
  classical
  obtain ⟨hcut,hfit,hzero,hcrit⟩ := hH
  have hcounts := native_odd_zero_defect_marker_counts H hodd hfit hzero
  have h1 : actualOrbitCount H 1 = 0 := by rcases hcounts with h | h <;> omega
  have h3 : actualOrbitCount H 3 = 1 := by rcases hcounts with h | h <;> omega
  let I := orbitRel.Quotient H (Fin (b+3))
  let A := {o : I // Nat.card o.orbit = 3}
  have hu := Nat.card_eq_one_iff_unique.mp (show Nat.card A = 1 from h3)
  let : Subsingleton A := hu.1
  let o : A := Classical.choice hu.2
  let x := o.val.out
  let ox : I := Quotient.mk'' x
  have ho : ox = o.val := Quotient.out_eq' o.val
  have hx : Nat.card (orbit H x) = 3 := by
    change Nat.card ox.orbit = 3
    rw [ho]
    exact o.property
  obtain ⟨u,hrange,hmark⟩ := exists_marked_full_orbit H x hx (hfit.full_three_orbit x hx)
  have hext (j : Fin b) : IsPGroup 2 (transitiveConstituent H
      (Quotient.mk'' (singleTripleSourceExterior u j))) := by
    let z := singleTripleSourceExterior u j
    let a : I := Quotient.mk'' z
    rcases hfit a with hbin | hfull
    · exact hbin
    · have he : a = o.val := congrArg Subtype.val (Subsingleton.elim (⟨a,hfull.1⟩ : A) o)
      have hz : z ∈ orbit H x := orbitRel.Quotient.mem_orbit.mpr (he.trans ho.symm)
      exact (singleTripleSourceExterior_notMem_marker u j (hrange.symm ▸ hz)).elim
  obtain ⟨S,hB,hfull,hS⟩ := exists_fullSingleTriple_of_marked_binaryExterior H u hmark hext
  refine ⟨u,S,hB,hfull,hS,?_⟩
  have hW : 2 < W := (by decide : 2 < 3).trans (hx ▸ hcut x)
  have hfree (j : Fin b) : Nat.card (orbit H (singleTripleSourceExterior u j)) ≠ 1 :=
    orbit_card_ne_of_actualOrbitCount_eq_zero h1 (Quotient.mk'' (singleTripleSourceExterior u j))
  obtain ⟨y,_,hy3,hybad⟩ := exists_uncovered_binary_movingPoint hfit hcrit
  have hy : y ∉ Set.range u := by
    intro h
    have he : orbit H y = orbit H x := orbit_eq_iff.mpr (hrange ▸ h)
    exact hy3 (he.symm ▸ hx)
  obtain ⟨j,rfl⟩ := (singleTripleSource_marker_or_exterior u y).resolve_left hy
  have hs := singleTripleSource_inducesExterior u S
  rw [hS] at hs
  exact nativeBoundedBinaryError_of_exterior_and_pair hs (singleTripleComparison_inducesExterior S)
    (singleTripleComparison_inducesPair hfull)
    (fun z => (singleTripleComparator_pair_or_exterior b z).symm)
    (singleTripleComparison_isPGroup hB) hcut hW hfree ⟨j,hybad⟩

/-- Only the ordered support of the single full triple has to be marked
when counting the original subgroup from its literal sign pair. -/
theorem card_native_odd_zeroDefect_triple_le (b W : ℕ) (hodd : Odd (b+3)) :
    Nat.card {H : Subgroup (Perm (Fin (b+3))) // IsNativeOddZeroDefectBinaryError W H ∧
      0 < actualOrbitCount H 3} ≤ (b+3).descFactorial 3 *
        Nat.card {J : Subgroup (Perm (Fin (b+2))) // NativeBoundedBinaryError W J} := by
  let A := {H : Subgroup (Perm (Fin (b+3))) // IsNativeOddZeroDefectBinaryError W H ∧
    0 < actualOrbitCount H 3}
  let P (J : Subgroup (Perm (Fin (b+2)))) := NativeBoundedBinaryError W J
  let B := {H // HasFullSingleTripleComparison b P H}
  let C := {J : Subgroup (Perm (Fin (b+2))) // IsPGroup 2 J ∧ P J}
  let f (H : A) : B := ⟨H.val,exists_singleTripleCover H.val hodd H.property.1 H.property.2⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun H : B => H.val) h)
  let g (J : C) : {J // P J} := ⟨J.val,J.property.2⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun J : {J // P J} => J.val) h)
  exact (Nat.card_le_card_of_injective f hf).trans ((card_hasFullSingleTripleComparison_le b P).trans
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective g hg)))

/-- The odd single-triple sector is controlled by the preceding even
bounded binary-error estimate. -/
theorem native_odd_zeroDefect_triple_polynomial (W : ℕ)
    (hP : EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H)) :
    OddFamilyPolynomialForwardBound
      (fun _ H => IsNativeOddZeroDefectBinaryError W H ∧ 0 < actualOrbitCount H 3) := by
  apply odd_family_polynomial_of_predecessor_card_le
    (fun _ H => NativeBoundedBinaryError W H) _ 1 3 ?_ hP
  filter_upwards [eventually_ge_atTop 3] with n hn hodd
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, n = b+3 := ⟨n-3,by omega⟩
  rw [show b+3-1 = b+2 by omega]
  apply (card_native_odd_zeroDefect_triple_le b W hodd).trans
  rw [one_mul]
  exact Nat.mul_le_mul_right _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.le_succ _) _))

/-- All odd zero-defect subgroups outside the full critical orbit profile
are counted by the even binary-error family at the same cutoff. -/
theorem native_odd_zeroDefect_binary_polynomial (W : ℕ)
    (hP : EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H)) :
    OddFamilyPolynomialForwardBound (fun _ H => IsNativeOddZeroDefectBinaryError W H) := by
  intro k
  obtain ⟨A,hA,ha⟩ := native_odd_zeroDefect_singleton_polynomial W hP k
  obtain ⟨B,hB,hb⟩ := native_odd_zeroDefect_triple_polynomial W hP k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  intro hodd
  let P (H : Subgroup (Perm (Fin n))) := IsNativeOddZeroDefectBinaryError W H
  let Q (H : Subgroup (Perm (Fin n))) := 0 < actualOrbitCount H 1
  rw [← familyRatio_split n P Q]
  let d : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1 + ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hr : subgroupFamilyRatio n (fun H => P H ∧ ¬ Q H) ≤ B/d*S := by
    apply (familyRatio_mono n (Q := fun H => P H ∧ 0 < actualOrbitCount H 3) ?_).trans (hb hodd)
    rintro H ⟨hH,hcount⟩
    refine ⟨hH,?_⟩
    change ¬ 0 < actualOrbitCount H 1 at hcount
    rcases native_odd_zero_defect_marker_counts H hodd hH.2.1 hH.2.2.1 with h | h <;> omega
  calc
    _ ≤ A/d*S+B/d*S := add_le_add (ha hodd) hr
    _ = (A+B)/d*S := by rw [add_div,add_mul]

end Erdos1162

/-- info: 'Erdos1162.native_odd_zeroDefect_binary_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.native_odd_zeroDefect_binary_polynomial
