module

public import Erdos1162.NaturalSymmetricFourEven
public import Erdos1162.OddAdditiveMarkedPredecessor
import Mathlib.Tactic.NormNum

/-!
# Odd-degree bound for natural symmetric four-point actions

Assuming `EvenRemainderHasPolynomialForwardBounds`, `natural_symmetric_four_odd_polynomial` shows
that odd-degree subgroups with a full symmetric action on a marked four-point orbit satisfy every
inverse polynomial forward bound. Proper quotients of the marked action are compared with a marked
symmetric triple in the even predecessor, and the full local epimorphisms have a separate cold
bound.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- The proper quotients of the marked symmetric four-point action compare
with the marked symmetric triple in the even predecessor. The full local
epimorphisms have a separate cold bound. -/
theorem natural_symmetric_four_odd_polynomial (hEven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasNaturalSymmetricFourAction H) := by
  classical
  let U : Subgroup (Perm (Fin 4)) := ⊤
  let L : Subgroup (Perm (Fin 3)) := ⊤
  let D : ℝ := Nat.card (Perm (Fin 4) ≃* Perm (Fin 4))
  apply odd_polynomial_of_additive_marked_predecessor (w := 4) (by decide) (by decide)
    U 0 (by decide) (A := 1) (D := D) (a := 1/4)
    (by norm_num) (Nat.cast_nonneg _) (by norm_num) (by norm_num) _ hEven
  filter_upwards [] with b
  intro _
  have hcomp (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        Nat.card (OrbitQuotientMap J L) + D*(2:ℝ)^((1/4:ℝ)*b) := by
    rw [orbit_quotient_maps_congr J (Subgroup.topEquiv (G := Perm (Fin 4))),
      orbit_quotient_maps_congr J (Subgroup.topEquiv (G := Perm (Fin 3)))]
    exact natural_four_quotient_maps_real_le J
  have hmarked : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J L):ℝ)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+3))) // SafeOddSupportPredecessor H} := by
    rw [← Nat.cast_sum]
    exact_mod_cast card_odd_local_quotient_maps_sum_le_safe_predecessors (b := b) (by decide : Odd 3) L
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,one_mul,Nat.add_zero,mul_comm ((Nat.card (Subgroup (Perm (Fin b))):ℕ):ℝ)]
  exact add_le_add hmarked le_rfl

end Erdos1162

/-- info: 'Erdos1162.natural_symmetric_four_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.natural_symmetric_four_odd_polynomial
