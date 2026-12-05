module

public import Erdos1162.NaturalFourEpimorphismCount
public import Erdos1162.NaturalSymmetricFourEvenBudget
import Mathlib.Tactic.NormNum

/-!
# Even-degree bound for natural symmetric four-point actions

`evenPolynomialBound_naturalSymmetricFour` shows that even-degree subgroups inducing the full
symmetric group on a marked four-point orbit (`HasNaturalSymmetricFourAction`) satisfy every inverse
polynomial forward bound (`EvenFamilyPolynomialForwardBound`).
`evenPolynomialBound_orbitCutoff_naturalSymmetricFour` restricts this to subgroups whose orbits are
all shorter than `W`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter

namespace Erdos1162

/-- Even-degree subgroups with a full symmetric action on a marked four-point orbit satisfy
every inverse polynomial forward bound. -/
theorem evenPolynomialBound_naturalSymmetricFour :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNaturalSymmetricFourAction H) := by
  have hA : (0 : ℝ) ≤ Nat.card (Perm (Fin 4) ≃* Perm (Fin 4)) := Nat.cast_nonneg _
  refine natural_symmetric_four_even_polynomial_of_quotient_maps _ hA (Eventually.of_forall ?_)
  intro b J
  have hb : (1 / 4 : ℝ) * b ≤ (3 / 8 : ℝ) * b :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg b)
  have hexp : (2 : ℝ) ^ ((1 / 4 : ℝ) * b) ≤ (2 : ℝ) ^ ((3 / 8 : ℝ) * b) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hb
  have hquot := natural_four_quotient_maps_real_le J
  rw [orbit_quotient_maps_congr J (Subgroup.topEquiv (G := Perm (Fin 4))),
    orbit_quotient_maps_congr J (Subgroup.topEquiv (G := Perm (Fin 3)))]
  exact hquot.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp hA))

/-- The same bound restricted to subgroups whose orbits are all shorter than `W`. -/
theorem evenPolynomialBound_orbitCutoff_naturalSymmetricFour (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => HasOrbitCutoff W H ∧ HasNaturalSymmetricFourAction H) :=
  evenPolynomialBound_naturalSymmetricFour.mono fun _ _ _ hH => hH.2

end Erdos1162
