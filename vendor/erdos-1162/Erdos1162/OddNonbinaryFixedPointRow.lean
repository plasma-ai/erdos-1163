module

public import Erdos1162.EvenFixedPointForward
public import Erdos1162.OddSingletonBinaryDeletion
public import Erdos1162.OddZeroDefectPredecessorBudget
import all Erdos1162.OddPrimitivePredecessor

/-!
# Odd nonbinary subgroups with a common fixed point

`configurationEmbedding_isPGroup_of_even` shows that the canonical configurations in even degree are
2-groups, so deleting a common fixed point of a non-2-group of odd degree `b+1` leaves a subgroup
outside the even canonical family (`has_even_noncanonical_singleton_predecessor`).
`card_odd_nonbinary_fixed_point_le` bounds such subgroups by `b+1` times the even noncanonical
count, and `odd_nonbinary_fixed_point_polynomial` deduces every odd polynomial forward bound from
`EvenRemainderHasPolynomialForwardBounds`.
-/

@[expose] public section

open Equiv Filter

namespace Erdos1162

/-- The even canonical model has power-of-two order because its profile has
no symmetric triple marker. -/
theorem configurationEmbedding_isPGroup_of_even {n : ℕ} (hEven : Even n)
    (x : {x : DegreeConfiguration n // ConfigurationFull x}) :
    IsPGroup 2 (configurationEmbedding n x) := by
  have hparity : n % 2 = 0 := by
    obtain ⟨r, hr⟩ := hEven
    omega
  have hε : decide (n % 2 = 1) = false := by simp [hparity]
  have hvalid := (mem_profileFiber.mp x.val.1.property).1
  have hmarker : x.val.1.val.2 = false := by
    cases hs : x.val.1.val.2 <;> simp_all
  exact IsPGroup.of_card (by
    simpa only [hmarker, Bool.toNat_false, pow_zero, mul_one] using
      card_configurationEmbedding n x)

/-- Deleting a common fixed point cannot turn a nonbinary odd group into a
member of the even canonical family. -/
theorem has_even_noncanonical_singleton_predecessor {b : ℕ} (hEven : Even b)
    (H : Subgroup (Perm (Fin (b + 1)))) (hfix : HasCommonFixedPoint H)
    (hH : ¬ IsPGroup 2 H) :
    HasFixedSingletonPredecessor (fun J => J ∉ Set.range (configurationEmbedding b)) H := by
  obtain ⟨a, ha⟩ := hfix
  let J := H.comap (insertFixedSingleton a)
  have hJ : J.map (insertFixedSingleton a) = H :=
    map_comap_insertFixedSingleton_eq a H (fun g => ha g.val g.property)
  refine ⟨a, J, ?_, hJ⟩
  rintro ⟨x, hx⟩
  have hbin : IsPGroup 2 J := hx ▸ configurationEmbedding_isPGroup_of_even hEven x
  apply hH
  rw [← hJ]
  exact hbin.map (insertFixedSingleton a)

/-- Marking a common fixed point charges only a single position. -/
theorem card_odd_nonbinary_fixed_point_le (b : ℕ) (hOdd : Odd (b + 1)) :
    Nat.card {H : Subgroup (Perm (Fin (b + 1))) //
      HasCommonFixedPoint H ∧ ¬ IsPGroup 2 H} ≤
        (b + 1) * Nat.card {J : Subgroup (Perm (Fin b)) //
          J ∉ Set.range (configurationEmbedding b)} := by
  have hEven : Even b := by
    obtain ⟨r, hr⟩ := hOdd
    exact ⟨r, by omega⟩
  let P (J : Subgroup (Perm (Fin b))) := J ∉ Set.range (configurationEmbedding b)
  let A := {H : Subgroup (Perm (Fin (b + 1))) // HasCommonFixedPoint H ∧ ¬ IsPGroup 2 H}
  let mark (H : A) : {H // HasFixedSingletonPredecessor P H} :=
    ⟨H.val, has_even_noncanonical_singleton_predecessor hEven H.val H.property.1 H.property.2⟩
  have hinj : Function.Injective mark := fun _ _ h => Subtype.ext
    (congrArg (fun H : {H // HasFixedSingletonPredecessor P H} => H.val) h)
  exact (Nat.card_le_card_of_injective mark hinj).trans (card_hasFixedSingletonPredecessor_le b P)

/-- The odd nonbinary fixed-point family inherits every polynomial bound
from the even noncanonical remainder. -/
theorem odd_nonbinary_fixed_point_polynomial (hEven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasCommonFixedPoint H ∧ ¬ IsPGroup 2 H) := by
  apply odd_family_polynomial_of_predecessor_card_le
    (fun n H => H ∉ Set.range (configurationEmbedding n)) _ 1 1 ?_ hEven
  filter_upwards [eventually_ge_atTop 1] with n hn hOdd
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply (card_odd_nonbinary_fixed_point_le b hOdd).trans
  simp only [pow_one, one_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end Erdos1162
