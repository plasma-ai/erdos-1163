module

public import Erdos1162.OddZeroDefectPredecessorBudget
public import Erdos1162.OddZeroDefectOrbitGeometry
public import Erdos1162.OddSingletonBinaryDeletion

/-!
# Singleton sector of odd zero-defect binary errors

Defines `NativeBoundedBinaryError W`: native noncritical binary subgroups with orbit cutoff `W`.
`card_native_odd_zeroDefect_singleton_le` bounds the odd zero-defect binary errors of degree `b+1`
with a singleton orbit by `b+1` times the bounded binary errors of degree `b`, and
`native_odd_zeroDefect_singleton_polynomial` turns an even forward bound for
`NativeBoundedBinaryError W` into every odd polynomial forward bound for this sector.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction

namespace Erdos1162

/-- The even predecessor family at the same strict orbit cutoff. -/
def NativeBoundedBinaryError (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasOrbitCutoff W H ∧ IsNativeNoncriticalBinary H

theorem card_native_odd_zeroDefect_singleton_le (b W : ℕ) (hodd : Odd (b+1)) :
    Nat.card {H : Subgroup (Perm (Fin (b+1))) // IsNativeOddZeroDefectBinaryError W H ∧
      0 < actualOrbitCount H 1} ≤ (b+1) *
        Nat.card {J : Subgroup (Perm (Fin b)) // NativeBoundedBinaryError W J} := by
  let A := {H : Subgroup (Perm (Fin (b+1))) // IsNativeOddZeroDefectBinaryError W H ∧
    0 < actualOrbitCount H 1}
  let B := {H : Subgroup (Perm (Fin (b+1))) // HasOrbitCutoff W H ∧ IsPGroup 2 H ∧
    ∃ a : Fin (b+1), (∀ g : H, g.val a = a) ∧
      (∀ x : Fin (b+1), x ≠ a → ∃ g : H, g.val x ≠ x) ∧ HasNoncriticalMovingOrbitOutside a H}
  let f (H : A) : B := ⟨H.val, by
    obtain ⟨⟨hcut,hfit,hzero,hcrit⟩,hsingle⟩ := H.property
    obtain ⟨hbin,a,ha,hu⟩ := hfit.binary_uniqueFixedPoint_of_odd_zero_defect hodd hzero hsingle
    obtain ⟨x,hx,_,hbad⟩ := exists_uncovered_binary_movingPoint hfit hcrit
    have hxa : x ≠ a := by
      intro he
      subst x
      let : Fintype (orbit H.val a) := Fintype.ofFinite _
      have hf : a ∈ fixedPoints H.val (Fin (b+1)) := mem_fixedPoints.mpr ha
      have hc : Fintype.card (orbit H.val a) = 1 :=
        (mem_fixedPoints_iff_card_orbit_eq_one (M := H.val) (a := a)).mp hf
      rw [Nat.card_eq_fintype_card,hc] at hx
      exact (lt_irrefl _ hx).elim
    exact ⟨hcut,hbin,a,ha,hu,x,hxa,hbad⟩⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun H : B => H.val) h)
  have h := card_singleton_noncriticalBinary_le b W
  have hc : Nat.card {J : Subgroup (Perm (Fin b)) // IsNativeNoncriticalBinary J ∧ HasOrbitCutoff W J} =
      Nat.card {J : Subgroup (Perm (Fin b)) // NativeBoundedBinaryError W J} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_comm))
  rw [hc] at h
  exact (Nat.card_le_card_of_injective f hf).trans h

/-- The singleton sector has the odd polynomial forward bound whenever its
literal bounded binary predecessor family has the even forward bound. -/
theorem native_odd_zeroDefect_singleton_polynomial (W : ℕ)
    (hP : EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H)) :
    OddFamilyPolynomialForwardBound
      (fun _ H => IsNativeOddZeroDefectBinaryError W H ∧ 0 < actualOrbitCount H 1) := by
  apply odd_family_polynomial_of_predecessor_card_le
    (fun _ H => NativeBoundedBinaryError W H) _ 1 1 ?_ hP
  filter_upwards [eventually_ge_atTop 1] with n hn hodd
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, n = b+1 := ⟨n-1,by omega⟩
  rw [Nat.add_sub_cancel]
  have hcard := card_native_odd_zeroDefect_singleton_le b W hodd
  apply hcard.trans
  simp only [pow_one, one_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end Erdos1162

/-- info: 'Erdos1162.native_odd_zeroDefect_singleton_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.native_odd_zeroDefect_singleton_polynomial
