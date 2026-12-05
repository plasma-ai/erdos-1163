module

public import Erdos1162.EvenPrimitiveStrictCover
public import Erdos1162.OddMarkedNormalAxes
import all Erdos1162.CyclicOrbitDeletion
import all Erdos1162.FiveActionDeletion
import Mathlib.Tactic.NormNum

/-!
# Primitive actions on ten points

`HasPrimitiveTenAction H` says that `H` induces a primitive action on ten marked labels. Since ten
is not a prime power, such an action has a nonabelian minimal normal subgroup and hence a strict
semisimple cover on at most nine labels (`primitive_ten_hasStrictSemisimpleCover`). This gives
polynomial forward bounds at even ambient degrees (`primitive_ten_even_polynomial`) and, assuming
`EvenRemainderHasPolynomialForwardBounds`, at odd ambient degrees through a nine-label marked
predecessor (`primitive_ten_odd_polynomial`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The ambient subgroup induces a primitive action on ten marked labels. -/
def HasPrimitiveTenAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 10)), IsPreprimitive U (Fin 10) ∧
    ∃ u, InducesLocalAction H u U

private theorem ten_ne_prime_power (p d : ℕ) (hp : p.Prime) : 10 ≠ p^d := by
  intro h
  have h₂ : 2 ∣ p^d := h ▸ (by decide : 2 ∣ (10:ℕ))
  have h₅ : 5 ∣ p^d := h ▸ (by decide : 5 ∣ (10:ℕ))
  have htwo := (Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h₂)
  have hfive := (Nat.dvd_prime hp).mp (Nat.prime_five.dvd_of_dvd_pow h₅)
  omega

private theorem primitive_ten_exists_nonabelian_minimal_normal
    (U : Subgroup (Perm (Fin 10))) (hU : IsPreprimitive U (Fin 10)) :
    ∃ (M : Subgroup U), M.Normal ∧
      (∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧ ¬ IsMulCommutative M := by
  let := hU
  let : Nontrivial U := by
    obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 10) 1
    exact ⟨⟨g,1,fun h => (by decide : (0 : Fin 10) ≠ 1)
      (by simpa only [h,one_smul] using hg)⟩⟩
  obtain ⟨M,hM,hne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hM
  refine ⟨M,hM,hmin,fun hnc => ?_⟩
  let := hnc
  obtain ⟨p,d,hp,hd⟩ := primitive_commutative_minimal_normal_degree_prime_power hU
    (0 : Fin 10) M hne hmin
  exact ten_ne_prime_power p d hp ((Nat.card_fin 10).symm.trans hd)

/-- Primitive ten-point actions have a semisimple cover on at most nine labels. -/
theorem primitive_ten_hasStrictSemisimpleCover
    (U : Subgroup (Perm (Fin 10))) (hU : IsPreprimitive U (Fin 10)) :
    HasStrictSemisimpleCover U :=
  primitive_even_hasStrictSemisimpleCover_of_not_prime_power
    (by decide) (by decide) ten_ne_prime_power U hU

/-- A fixed primitive ten-point action has a polynomial forward bound at
even ambient degrees. -/
theorem fixed_primitive_ten_even_polynomial
    (U : Subgroup (Perm (Fin 10))) (hU : IsPreprimitive U (Fin 10)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨M,hM,hmin,hnc⟩ := primitive_ten_exists_nonabelian_minimal_normal U hU
  let := hM
  obtain ⟨K,hK,hrow⟩ :=
    primitive_nonabelian_minimal_normal_even_ambient_row U hU 0 M hmin hnc
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : (0:ℝ) < 1/16) hrow

/-- A fixed primitive ten-point action uses a nine-label marked predecessor
at odd ambient degrees. -/
theorem fixed_primitive_ten_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds)
    (U : Subgroup (Perm (Fin 10))) (hU : IsPreprimitive U (Fin 10)) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨M,hM,hmin,hnc⟩ := primitive_ten_exists_nonabelian_minimal_normal U hU
  let := hM
  obtain ⟨D,C,_,_,hcomp⟩ := primitive_nonabelian_minimal_normal_cover
    (by decide : 0 < 10) U hU M hmin hnc
  apply odd_local_action_polynomial_of_marked_comparator
    (D := semisimpleCoverWeight (U ⧸ M) D 0) (d := 2*D.n)
    (by decide : 2 ≤ 10) (by decide : Even 10) U C _ heven
  intro b J
  simpa only [semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one,mul_assoc] using hcomp b J

/-- All marked primitive ten-point actions satisfy the even forward bound. -/
theorem primitive_ten_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasPrimitiveTenAction H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // IsPreprimitive U (Fin 10)}
  apply (even_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val)
    (fun U => fixed_primitive_ten_even_polynomial U.val U.property)).mono
  rintro n _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

/-- All marked primitive ten-point actions satisfy the odd forward bound
from the even noncanonical remainder estimate. -/
theorem primitive_ten_odd_polynomial (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasPrimitiveTenAction H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // IsPreprimitive U (Fin 10)}
  apply (odd_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val)
    (fun U => fixed_primitive_ten_odd_polynomial heven U.val U.property)).mono
  rintro n _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.primitive_ten_hasStrictSemisimpleCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_ten_hasStrictSemisimpleCover

/-- info: 'Erdos1162.primitive_ten_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_ten_even_polynomial

/-- info: 'Erdos1162.primitive_ten_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_ten_odd_polynomial
