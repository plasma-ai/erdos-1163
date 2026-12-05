module

public import Erdos1162.BinaryPairWidth
import Mathlib.Tactic.Ring

/-!
# Pair coordinates for eight-pair binary actions

For eight pairs, `pairCoordinates` injects binary point functions into sixteen coordinates
consisting of eight base-point values and eight pair sums. For a group element `g`, let `t` and `a`
be the block permutation and displacement of `g⁻¹`, respectively. Then `pairCoordinates_shift`
identifies the action of shifting by `g` in these coordinates with the linear map
`binaryPairAffineRow t a`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv BinaryPermutationGeneration

abbrev BinaryEightRows := Fin 8 → ZMod 2
abbrev BinaryPairRows := Fin 16 → ZMod 2

/-- The inverse top and the actual destination offset act on the zero and
sum layers of the point function. -/
def binaryPairAffineRow (t : Perm (Fin 8)) (a : BinaryEightRows) :
    BinaryPairRows →ₗ[ZMod 2] BinaryPairRows where
  toFun v := Fin.append
    (fun j => v (Fin.castAdd 8 (t j)) + a j * v (Fin.natAdd 8 (t j)))
    (fun j => v (Fin.natAdd 8 (t j)))
  map_add' v w := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.add_apply]
      ring
    · simp only [Fin.append_right, Pi.add_apply]
  map_smul' c v := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]

namespace CyclicBlockCoordinates

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

/-- The pair coordinates `(z | s)` of a point function: the lower block holds its
values `z_j` at the base points and the upper block its pair sums `s_j`. -/
def pairCoordinates : (I → ZMod 2) →ₗ[ZMod 2] BinaryPairRows where
  toFun v := Fin.append (fun j => v (E.coordinateEquiv (j,0))) (E.pairSum v)
  map_add' v w := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.add_apply]
    · simp only [Fin.append_right, map_add, Pi.add_apply]
  map_smul' c v := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
    · simp only [Fin.append_right, map_smul, Pi.smul_apply, RingHom.id_apply]

theorem pairCoordinates_left (v : I → ZMod 2) (j : Fin 8) :
    E.pairCoordinates v (Fin.castAdd 8 j) = v (E.coordinateEquiv (j,0)) := by
  change Fin.append (fun j => v (E.coordinateEquiv (j,0))) (E.pairSum v) (Fin.castAdd 8 j) = _
  exact Fin.append_left _ _ _

theorem pairCoordinates_right (v : I → ZMod 2) (j : Fin 8) :
    E.pairCoordinates v (Fin.natAdd 8 j) = E.pairSum v j := by
  change Fin.append (fun j => v (E.coordinateEquiv (j,0))) (E.pairSum v) (Fin.natAdd 8 j) = _
  exact Fin.append_right _ _ _

theorem pairCoordinates_injective : Function.Injective E.pairCoordinates := by
  intro v w h
  funext p
  obtain ⟨⟨j,b⟩,rfl⟩ := E.coordinateEquiv.surjective p
  have h₀ := congrFun h (Fin.castAdd 8 j)
  rw [E.pairCoordinates_left, E.pairCoordinates_left] at h₀
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
  · exact h₀
  · have h₁ := congrFun h (Fin.natAdd 8 j)
    rw [E.pairCoordinates_right, E.pairCoordinates_right] at h₁
    change v (E.coordinateEquiv (j,0)) + v (E.coordinateEquiv (j,1)) = w (E.coordinateEquiv (j,0)) + w (E.coordinateEquiv (j,1)) at h₁
    rw [h₀] at h₁
    exact add_left_cancel h₁

/-- The linear row map intertwines the actual original action with its
literal inverse-top and offset rows. -/
theorem pairCoordinates_shift (g : T) (t : Perm (Fin 8)) (a : BinaryEightRows)
    (ht : E.blockPerm g⁻¹ = t) (ha : E.displacement g⁻¹ = a) (v : I → ZMod 2) :
    E.pairCoordinates (shift g v) = binaryPairAffineRow t a (E.pairCoordinates v) := by
  funext b
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) b
  · rw [E.pairCoordinates_left]
    change v (g⁻¹.val (E.coordinateEquiv (j,0))) =
      Fin.append (fun j => E.pairCoordinates v (Fin.castAdd 8 (t j)) +
        a j * E.pairCoordinates v (Fin.natAdd 8 (t j)))
        (fun j => E.pairCoordinates v (Fin.natAdd 8 (t j))) (Fin.castAdd 8 j)
    rw [Fin.append_left, E.pairCoordinates_left, E.pairCoordinates_right,
      E.apply_coordinateEquiv, ht, zero_add, ha]
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (a j) with h | h
    · simp [h]
    · rw [h, one_mul]
      change v (E.coordinateEquiv (t j,1)) = v (E.coordinateEquiv (t j,0)) +
        (v (E.coordinateEquiv (t j,0)) + v (E.coordinateEquiv (t j,1)))
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [E.pairCoordinates_right]
    change v (g⁻¹.val (E.coordinateEquiv (j,0))) + v (g⁻¹.val (E.coordinateEquiv (j,1))) =
      Fin.append (fun j => E.pairCoordinates v (Fin.castAdd 8 (t j)) +
        a j * E.pairCoordinates v (Fin.natAdd 8 (t j)))
        (fun j => E.pairCoordinates v (Fin.natAdd 8 (t j))) (Fin.natAdd 8 j)
    rw [Fin.append_right, E.pairCoordinates_right, E.apply_coordinateEquiv, E.apply_coordinateEquiv, ht, ha]
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (a j) with h | h
    · simp [h,pairSum]
    · rw [h, zero_add, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      rfl

end CyclicBlockCoordinates
end Erdos1162
