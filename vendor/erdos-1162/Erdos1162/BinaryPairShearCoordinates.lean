module

public import Erdos1162.LeadingMonomials
public import Erdos1162.BinaryPermutationGeneration
public import Erdos1162.CyclicBlockCoordinateExistence
import Mathlib.Tactic.Abel

/-!
# Pair-layer polynomial coordinates and shears

For sixteen labelled pairs, `pairValueCoordinates` records the zero-point values and pair sums, and
`pairPolynomialCoordinates` expresses both layers in monomial coordinates. For a lift of a Boolean
coordinate translation, the shift difference is the derivative in both layers, with an additional
lower-layer term depending on the upper layer (`pairPolynomialCoordinates_shift_sub_translation`).
For a kernel flip with monomial displacement, the difference has zero upper layer and lower layer
equal to that monomial times the original pair-sum layer
(`pairPolynomialCoordinates_shift_sub_kernel_monomial`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162

open AlgebraicNormalForm
open BinaryPermutationGeneration

namespace CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- The value of a function at `c^β t_i` is its value at `t_i` plus `β` times its pair sum
`f(t_i) + f(c t_i)`. -/
theorem apply_coordinateEquiv_eq_add_mul (f : X → ZMod 2) (i : I) (β : ZMod 2) :
    f (F.coordinateEquiv (i, β)) = f (F.coordinateEquiv (i, 0)) +
      β * (f (F.coordinateEquiv (i, 0)) + f (F.coordinateEquiv (i, 1))) := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) β with rfl | rfl
  · rw [zero_mul, add_zero]
  · rw [one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Reversible pair-layer coordinates on the literal action, with the
zero value as the first layer and the pair sum as the second. -/
def pairValueCoordinates (e : I ≃ Fin 16) :
    (X → ZMod 2) ≃ₗ[ZMod 2] ((Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)) where
  toFun f := (fun j => f (F.coordinateEquiv (e.symm j, 0)),
    fun j => f (F.coordinateEquiv (e.symm j, 0)) + f (F.coordinateEquiv (e.symm j, 1)))
  invFun v x := v.1 (e (F.coordinateEquiv.symm x).1) + (F.coordinateEquiv.symm x).2 * v.2 (e (F.coordinateEquiv.symm x).1)
  left_inv f := by
    funext x
    obtain ⟨⟨i,b⟩, rfl⟩ := F.coordinateEquiv.surjective x
    simpa only [Equiv.symm_apply_apply] using (F.apply_coordinateEquiv_eq_add_mul f i b).symm
  right_inv v := by
    apply Prod.ext
    · funext j
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, zero_mul, add_zero]
    · funext j
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, zero_mul, add_zero, one_mul]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  map_add' f g := by
    apply Prod.ext <;> funext j
    · rfl
    · exact add_add_add_comm _ _ _ _
  map_smul' c f := by
    apply Prod.ext <;> funext j
    · rfl
    · exact (mul_add _ _ _).symm

/-- Monomial coordinates in each literal pair layer. -/
def pairPolynomialCoordinates (e : I ≃ Fin 16) :
    (X → ZMod 2) ≃ₗ[ZMod 2] ((Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)) :=
  (F.pairValueCoordinates e).trans (moebiusEquiv.prodCongr moebiusEquiv)

/-- Shift both pair layers by the actual top permutation and the original offset. -/
theorem pairValueCoordinates_shift (e : I ≃ Fin 16) (u : U) (f : X → ZMod 2) :
    F.pairValueCoordinates e (shift u f) =
      (fun j => f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 0)) +
        F.displacement u⁻¹ (e.symm j) *
          (f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 0)) + f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 1))),
       fun j => f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 0)) + f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 1))) := by
  apply Prod.ext
  · funext j
    change f (u⁻¹.val (F.coordinateEquiv (e.symm j, 0))) = _
    rw [F.apply_coordinateEquiv, zero_add]
    exact F.apply_coordinateEquiv_eq_add_mul f _ _
  · funext j
    change f (u⁻¹.val (F.coordinateEquiv (e.symm j, 0))) + f (u⁻¹.val (F.coordinateEquiv (e.symm j, 1))) = _
    rw [F.apply_coordinateEquiv, F.apply_coordinateEquiv, zero_add,
      F.apply_coordinateEquiv_eq_add_mul f _ (F.displacement u⁻¹ (e.symm j)),
      F.apply_coordinateEquiv_eq_add_mul f _ (1 + F.displacement u⁻¹ (e.symm j)), add_add_add_comm,
      CharTwo.add_self_eq_zero, zero_add, ← add_mul, add_left_comm, CharTwo.add_self_eq_zero,
      add_zero, one_mul]

/-- A lift of a Boolean point translation differentiates each layer. The
actual offset can add any term in the lower layer. -/
theorem pairPolynomialCoordinates_shift_sub_translation
    (e : I ≃ Fin 16) (u : U) (i : Fin 4)
    (hu : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (f : X → ZMod 2) :
    ∃ A : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2),
      F.pairPolynomialCoordinates e (shift u f - f) =
        (derivative i (F.pairPolynomialCoordinates e f).1 + A (F.pairPolynomialCoordinates e f).2,
          derivative i (F.pairPolynomialCoordinates e f).2) := by
  let a : Fin 16 → ZMod 2 := fun j => F.displacement u⁻¹ (e.symm j)
  let z := (F.pairValueCoordinates e f).1
  let s := (F.pairValueCoordinates e f).2
  have h : F.pairValueCoordinates e (shift u f) = (AlgebraicNormalForm.translation i z + a * AlgebraicNormalForm.translation i s, AlgebraicNormalForm.translation i s) := by
    rw [F.pairValueCoordinates_shift]
    apply Prod.ext <;> funext j <;> dsimp only <;> rw [hu] <;> rfl
  -- The correction map `C_{a,i} = M ∘ m_a ∘ τ_i ∘ M`.
  let C : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
    moebiusTransform ∘ₗ LinearMap.mulLeft (ZMod 2) a ∘ₗ AlgebraicNormalForm.translation i ∘ₗ
      moebiusTransform
  refine ⟨C, ?_⟩
  apply Prod.ext
  · change moebiusTransform ((F.pairValueCoordinates e (shift u f - f)).1) =
      derivative i (moebiusTransform z) + C (moebiusTransform s)
    rw [map_sub, h]
    change moebiusTransform (AlgebraicNormalForm.translation i z + a * AlgebraicNormalForm.translation i s - z) =
      moebiusTransform (AlgebraicNormalForm.translation i (moebiusTransform (moebiusTransform z)) - moebiusTransform (moebiusTransform z)) +
        moebiusTransform (a * AlgebraicNormalForm.translation i (moebiusTransform (moebiusTransform s)))
    rw [moebiusTransform_involutive, moebiusTransform_involutive, map_sub, map_add, map_sub]
    abel
  · change moebiusTransform ((F.pairValueCoordinates e (shift u f - f)).2) = derivative i (moebiusTransform s)
    rw [map_sub, h]
    change moebiusTransform (AlgebraicNormalForm.translation i s - s) =
      moebiusTransform (AlgebraicNormalForm.translation i (moebiusTransform (moebiusTransform s)) - moebiusTransform (moebiusTransform s))
    rw [moebiusTransform_involutive]

/-- An actual correlated kernel element applies the monomial shear.
Using its inverse as the group operator exposes its forward bit vector. -/
theorem pairPolynomialCoordinates_shift_sub_kernel_function
    (e : I ≃ Fin 16) (k : F.blockKernel) (f : X → ZMod 2) :
    F.pairPolynomialCoordinates e (shift (k.val⁻¹) f - f) =
      (moebiusTransform ((fun j => F.displacement k (e.symm j)) * moebiusTransform (F.pairPolynomialCoordinates e f).2), 0) := by
  let z := (F.pairValueCoordinates e f).1
  let s := (F.pairValueCoordinates e f).2
  let a : Fin 16 → ZMod 2 := fun j => F.displacement k (e.symm j)
  have h : F.pairValueCoordinates e (shift (k.val⁻¹) f) = (z + a * s, s) := by
    rw [F.pairValueCoordinates_shift, inv_inv]
    have hk : F.blockPerm k.val = 1 := k.property
    simp only [hk, Equiv.Perm.one_apply]
    rfl
  apply Prod.ext
  · change moebiusTransform ((F.pairValueCoordinates e (shift (k.val⁻¹) f - f)).1) =
      moebiusTransform (a * moebiusTransform (moebiusTransform s))
    rw [map_sub, h]
    change moebiusTransform (z + a * s - z) = moebiusTransform (a * moebiusTransform (moebiusTransform s))
    rw [moebiusTransform_involutive]
    exact congrArg (fun v : Fin 16 → ZMod 2 => moebiusTransform v) (add_sub_cancel_left z _)
  · change moebiusTransform ((F.pairValueCoordinates e (shift (k.val⁻¹) f - f)).2) = 0
    rw [map_sub, h]
    change moebiusTransform (s-s) = 0
    simp

/-- A kernel element whose displacement is the monomial function `x^{S(b)}` multiplies the
pair-sum layer by the monomial `b`. -/
theorem pairPolynomialCoordinates_shift_sub_kernel_monomial
    (e : I ≃ Fin 16) (k : F.blockKernel) (b : Fin 16)
    (hk : ∀ j, F.displacement k (e.symm j) = monomialFunction (digitSet b) j)
    (f : X → ZMod 2) :
    F.pairPolynomialCoordinates e (shift (k.val⁻¹) f - f) =
      (monomialMul b (F.pairPolynomialCoordinates e f).2, 0) := by
  rw [F.pairPolynomialCoordinates_shift_sub_kernel_function, funext hk, monomialMul_apply]

end CyclicBlockCoordinates
end Erdos1162
