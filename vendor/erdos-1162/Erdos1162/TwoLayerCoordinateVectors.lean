module

public import Erdos1162.BinaryPairShearCoordinates
public import Erdos1162.LeadingMonomials

/-! Two-layer coordinate vectors and the translation that lowers a leading monomial.

The stacking isomorphism `σ(z, s) = (z | s)` places the lower layer `z` at the positions
`0, …, 15` and the upper layer `s` at the positions `16, …, 31`, so the coefficient of the
two-layer monomial `(ℓ, a)` sits at its position `p(ℓ, a)`. The two-layer coordinate vector of a
function `f` on sixteen pairs of points is `Ψ_e(f) = σ(Γ_e(f))`, a linear isomorphism onto
`𝔽₂³²`, where `Γ_e(f) = (M z, M s)` are the two-layer coordinates
`CyclicBlockCoordinates.pairPolynomialCoordinates`. An element `u` that translates the numbered
blocks by `e_i` deletes the variable `i` from a leading two-layer monomial of `f` containing it, in
either layer: if `f` has leading coordinate `p(ℓ, a)` under `Ψ_e` and `i ∈ S(a)`, then `u · f - f`
has leading coordinate `p(ℓ, a \ i)`. -/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

namespace AlgebraicNormalForm

open TwoLayerMonomial

/-- The stacking isomorphism `σ(z, s) = (z | s)` from pairs of coefficient vectors to vectors of
`𝔽₂³²`: the lower layer `z` fills the positions `0, …, 15` and the upper layer `s` the positions
`16, …, 31`. Its inverse sends `w` to `((w_a)_a, (w_{16 + a})_a)`. -/
def stackingEquiv : ((Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)) ≃ₗ[ZMod 2] Fin (16 + 16) → ZMod 2 where
  toFun w := Fin.append w.1 w.2
  invFun v := (fun a => v (Fin.castAdd 16 a), fun a => v (Fin.natAdd 16 a))
  map_add' w w' := by
    funext x
    induction x using Fin.addCases with
    | left a => simp only [Prod.fst_add, Prod.snd_add, Fin.append_left, Pi.add_apply]
    | right a => simp only [Prod.fst_add, Prod.snd_add, Fin.append_right, Pi.add_apply]
  map_smul' r w := by
    funext x
    induction x using Fin.addCases with
    | left a => simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_left, Pi.smul_apply,
        RingHom.id_apply]
    | right a => simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_right, Pi.smul_apply,
        RingHom.id_apply]
  left_inv w := by
    simp only [Fin.append_left, Fin.append_right]
  right_inv v := by
    funext x
    induction x using Fin.addCases with
    | left a => simp only [Fin.append_left]
    | right a => simp only [Fin.append_right]

/-- The stacking isomorphism sends `(z, s)` to the stacked vector `(z | s)`. -/
theorem stackingEquiv_apply (z s : Fin 16 → ZMod 2) : stackingEquiv (z, s) = Fin.append z s := by
  simp only [stackingEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]

/-- The entry of `σ(z, s)` at the position of `(lower, a)` is `z_a`. -/
@[simp]
theorem stackingEquiv_apply_position_lower (w : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2))
    (a : Fin 16) : stackingEquiv w (position (.lower, a)) = w.1 a := by
  obtain ⟨z, s⟩ := w
  rw [stackingEquiv_apply, position_lower, Fin.append_left]

/-- The entry of `σ(z, s)` at the position of `(upper, a)` is `s_a`. -/
@[simp]
theorem stackingEquiv_apply_position_upper (w : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2))
    (a : Fin 16) : stackingEquiv w (position (.upper, a)) = w.2 a := by
  obtain ⟨z, s⟩ := w
  rw [stackingEquiv_apply, position_upper, Fin.append_right]

/-- The inverse of the stacking isomorphism reads the two layers at the positions of the
two-layer monomials: `σ⁻¹(w) = ((w_{p(lower, a)})_a, (w_{p(upper, a)})_a)`. -/
theorem stackingEquiv_symm_apply (v : Fin (16 + 16) → ZMod 2) :
    stackingEquiv.symm v =
      (fun a => v (position (.lower, a)), fun a => v (position (.upper, a))) := by
  simp only [stackingEquiv, LinearEquiv.coe_symm_mk, position_lower, position_upper]

end AlgebraicNormalForm

namespace CyclicBlockCoordinates

open AlgebraicNormalForm TwoLayerMonomial BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I) (e : I ≃ Fin 16)

/-- The two-layer coordinate vector `Ψ_e = σ ∘ Γ_e`, a linear isomorphism from the functions on
`X` onto `𝔽₂³²`: the coefficient of `(lower, a)` in `Ψ_e(f)` is `(M z)_a` and that of `(upper, a)`
is `(M s)_a`, where `z_j = f(t_{e⁻¹(j)})` are the values of `f` at the base points
`t_i = φ(i, 0)` and `s_j = f(t_{e⁻¹(j)}) + f(c t_{e⁻¹(j)})` its pair sums, with
`c t_i = φ(i, 1)`. -/
def twoLayerCoordinateVector : (X → ZMod 2) ≃ₗ[ZMod 2] Fin (16 + 16) → ZMod 2 :=
  (C.pairPolynomialCoordinates e).trans stackingEquiv

/-- The two-layer coordinate vector is the stacked two-layer coordinates: `Ψ_e(f) = σ(Γ_e(f))`. -/
theorem twoLayerCoordinateVector_apply (f : X → ZMod 2) :
    C.twoLayerCoordinateVector e f = stackingEquiv (C.pairPolynomialCoordinates e f) :=
  LinearEquiv.trans_apply f

/-- The two-layer coordinates are `Γ_e(f) = (M z, M s)`. -/
private theorem pairPolynomialCoordinates_eq (f : X → ZMod 2) :
    C.pairPolynomialCoordinates e f =
      (moebiusTransform fun j => f (C.coordinateEquiv (e.symm j, 0)),
        moebiusTransform fun j =>
          f (C.coordinateEquiv (e.symm j, 0)) + f (C.coordinateEquiv (e.symm j, 1))) := by
  simp only [pairPolynomialCoordinates, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    coe_moebiusEquiv, pairValueCoordinates, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]

/-- The coefficient of `(lower, a)` in `Ψ_e(f)` is `(M z)_a`, with `z_j = f(t_{e⁻¹(j)})` and
`t_i = φ(i, 0)`. -/
theorem twoLayerCoordinateVector_apply_position_lower (f : X → ZMod 2) (a : Fin 16) :
    C.twoLayerCoordinateVector e f (position (.lower, a)) =
      moebiusTransform (fun j => f (C.coordinateEquiv (e.symm j, 0))) a := by
  rw [twoLayerCoordinateVector_apply, stackingEquiv_apply_position_lower,
    pairPolynomialCoordinates_eq]

/-- The coefficient of `(upper, a)` in `Ψ_e(f)` is `(M s)_a`, with
`s_j = f(t_{e⁻¹(j)}) + f(c t_{e⁻¹(j)})`, `t_i = φ(i, 0)` and `c t_i = φ(i, 1)`. -/
theorem twoLayerCoordinateVector_apply_position_upper (f : X → ZMod 2) (a : Fin 16) :
    C.twoLayerCoordinateVector e f (position (.upper, a)) =
      moebiusTransform (fun j =>
        f (C.coordinateEquiv (e.symm j, 0)) + f (C.coordinateEquiv (e.symm j, 1))) a := by
  rw [twoLayerCoordinateVector_apply, stackingEquiv_apply_position_upper,
    pairPolynomialCoordinates_eq]

/-- A translation lowers the leading monomial in either layer: let `u ∈ U` satisfy
`π(u⁻¹)(e⁻¹(j)) = e⁻¹(j + e_i)` for every `j`. If `f` has leading coordinate `p(ℓ, a)` under
`Ψ_e` and `i ∈ S(a)`, then `u · f - f` has leading coordinate `p(ℓ, a \ i)` under `Ψ_e`. -/
theorem isLeadingCoordinate_shift_sub {i : Fin 4} {u : U}
    (hu : ∀ j, C.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) {f : X → ZMod 2}
    {ℓ : Layer} {a : Fin 16} (hi : i ∈ digitSet a)
    (hf : IsLeadingCoordinate (C.twoLayerCoordinateVector e).toLinearMap f (position (ℓ, a))) :
    IsLeadingCoordinate (C.twoLayerCoordinateVector e).toLinearMap (shift u f - f)
      (position (ℓ, digitErase a i)) := by
  obtain ⟨A, hA⟩ := C.pairPolynomialCoordinates_shift_sub_translation e u i hu f
  rw [isLeadingCoordinate_iff_isLeadingPosition, LinearEquiv.coe_toLinearMap,
    twoLayerCoordinateVector_apply] at hf ⊢
  rw [← Prod.eta (C.pairPolynomialCoordinates e f), stackingEquiv_apply] at hf
  rw [hA, stackingEquiv_apply]
  cases ℓ with
  | lower => exact isLeadingPosition_append_derivative_of_lower A hi hf
  | upper => exact isLeadingPosition_append_derivative_of_upper A hi hf

end CyclicBlockCoordinates

end Erdos1162
