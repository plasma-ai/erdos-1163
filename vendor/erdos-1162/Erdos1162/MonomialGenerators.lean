module

public import Erdos1162.CycleCoverGenerators
public import Erdos1162.WreathCoordinateRepresentation
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.StdBasis

/-! Generators of monomial representations and of coordinate representations.

Let `I` be finite and let `ρ` be a representation of `G` on `k^I` in which `g` acts monomially:
`(ρ(g) v)_i = a_i v_{σ⁻¹ i}` with a permutation `σ` of `I` and nonzero scalars `a_i`. The unit
vectors satisfy `ρ(g) e_i = a_{σ(i)} e_{σ(i)}`, and the coordinate functions satisfy
`ρ^*(g) e_i^* = a_{σ(i)}⁻¹ e_{σ(i)}^*`. So for seeds `s 0, …, s (r - 1)` of `σ`, both `ρ` and its
dual have uniform generator bound `r`.

For a homomorphism `φ : G → W(D, Q, I)` and a representation `ℓ` of `D` on the one-dimensional
space `k`, each `ℓ(d)` is multiplication by the nonzero scalar `ℓ(d) 1`. So the coordinate
representation is monomial in this sense, with `σ` the permutation of `I` given by `q(g)`. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162

variable {k G I : Type*} [Field k] [Group G]

/-- An element acting monomially on `k^I` moves the unit vectors:
`ρ(g) e_i = a_{σ(i)} e_{σ(i)}`. -/
private theorem apply_single_of_monomial (ρ : Representation k G (I → k)) (g : G)
    {σ : Equiv.Perm I} {a : I → k} (hρ : ∀ v i, ρ g v i = a i * v (σ⁻¹ i)) [DecidableEq I]
    (i : I) : ρ g (Pi.single i 1) = a (σ i) • Pi.single (σ i) 1 := by
  funext j
  rw [hρ, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = σ i
  · subst hj
    simp
  · have hj' : σ⁻¹ j ≠ i := fun h => hj (by rw [← h]; simp)
    rw [Pi.single_eq_of_ne hj', Pi.single_eq_of_ne hj, mul_zero, mul_zero]

/-- An element acting monomially on `k^I` moves the coordinate functions of the dual:
`ρ^*(g) e_i^* = a_{σ(i)}⁻¹ e_{σ(i)}^*`. -/
private theorem dual_apply_proj_of_monomial (ρ : Representation k G (I → k)) (g : G)
    {σ : Equiv.Perm I} {a : I → k} (ha : ∀ i, a i ≠ 0) (hρ : ∀ v i, ρ g v i = a i * v (σ⁻¹ i))
    (i : I) :
    ρ.dual g (LinearMap.proj i) = (a (σ i))⁻¹ • (LinearMap.proj (σ i) : (I → k) →ₗ[k] k) := by
  refine LinearMap.ext fun v => ?_
  -- `v = ρ(g) (ρ(g⁻¹) v)`, read at the index `σ(i)`
  have hv : v (σ i) = a (σ i) * ρ g⁻¹ v i := by
    have hw : ρ g (ρ g⁻¹ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one ρ, Module.End.one_apply]
    have h := hρ (ρ g⁻¹ v) (σ i)
    rwa [hw, show σ⁻¹ (σ i) = i by simp] at h
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul, hv, ← mul_assoc,
    inv_mul_cancel₀ (ha (σ i)), one_mul]

/-- **Monomial coordinates.** Let `I` be finite and let `g` act on `k^I` by
`(ρ(g) v)_i = a_i v_{σ⁻¹ i}` with a permutation `σ` of `I` and nonzero scalars `a_i`. If
`s 0, …, s (r - 1)` are seeds for `σ`, then `ρ` has uniform generator bound `r`. -/
theorem SubrepresentationsGeneratedByAtMost.of_monomial [Finite I]
    (ρ : Representation k G (I → k)) (g : G) {σ : Equiv.Perm I} {a : I → k} (ha : ∀ i, a i ≠ 0)
    (hρ : ∀ v i, ρ g v i = a i * v (σ⁻¹ i)) {r : ℕ} {s : Fin r → I} (hs : IsSeeds σ s) :
    SubrepresentationsGeneratedByAtMost ρ r := by
  classical
  refine SubrepresentationsGeneratedByAtMost.of_isSeeds ρ g (b := fun i => Pi.single i 1) ?_
    (fun i => ha (σ i)) (apply_single_of_monomial ρ g hρ) hs
  have h := (Pi.basisFun k I).span_eq
  rwa [show ⇑(Pi.basisFun k I) = fun i => Pi.single i 1 from funext fun i => by simp] at h

/-- **Monomial coordinates, dual.** Let `I` be finite and let `g` act on `k^I` by
`(ρ(g) v)_i = a_i v_{σ⁻¹ i}` with a permutation `σ` of `I` and nonzero scalars `a_i`. If
`s 0, …, s (r - 1)` are seeds for `σ`, then the dual representation `ρ^*` has uniform generator
bound `r`. -/
theorem SubrepresentationsGeneratedByAtMost.dual_of_monomial [Finite I]
    (ρ : Representation k G (I → k)) (g : G) {σ : Equiv.Perm I} {a : I → k} (ha : ∀ i, a i ≠ 0)
    (hρ : ∀ v i, ρ g v i = a i * v (σ⁻¹ i)) {r : ℕ} {s : Fin r → I} (hs : IsSeeds σ s) :
    SubrepresentationsGeneratedByAtMost ρ.dual r := by
  classical
  refine SubrepresentationsGeneratedByAtMost.of_isSeeds ρ.dual g
    (b := fun i => (LinearMap.proj i : (I → k) →ₗ[k] k)) ?_ (fun i => inv_ne_zero (ha (σ i)))
    (dual_apply_proj_of_monomial ρ g ha hρ) hs
  -- the coordinate functions form the dual basis of the unit vectors
  have hproj : (fun i => (LinearMap.proj i : (I → k) →ₗ[k] k)) = (Pi.basisFun k I).dualBasis :=
    funext fun i => LinearMap.ext fun v => by simp
  rw [hproj]
  exact (Pi.basisFun k I).dualBasis.span_eq

variable {D Q : Type*} [Group D] [Group Q] [MulAction Q I]

/-- The coordinate representation formed with a representation `ℓ` of `D` on the
one-dimensional space `k` acts monomially: `(a • v)_i = ℓ(b_i(a))(1) v_{q(a)⁻¹ i}`, with
nonzero scalars `ℓ(b_i(a))(1)`. -/
private theorem wreathCoordinateRepresentation_apply_eq_mul (φ : G →* WreathProduct D Q I)
    (ℓ : Representation k D k) (a : G) (v : I → k) (i : I) :
    wreathCoordinateRepresentation φ ℓ a v i =
      ℓ ((φ a).left i) 1 * v ((MulAction.toPerm (φ a).right)⁻¹ i) := by
  rw [wreathCoordinateRepresentation_apply, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul,
    mul_one]
  rfl

/-- A representation of `D` on the one-dimensional space `k` acts by nonzero scalars. -/
private theorem representation_apply_one_ne_zero (ℓ : Representation k D k) (d : D) :
    ℓ d 1 ≠ 0 := by
  intro h
  have h1 : ℓ d⁻¹ (ℓ d 1) = 1 := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one ℓ, Module.End.one_apply]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **Wreath coordinates.** Let `I` be finite, `φ : G → W(D, Q, I)` a homomorphism, `ℓ` a
representation of `D` on the one-dimensional space `k` and `g ∈ G`. If `s 0, …, s (r - 1)` are
seeds for the permutation of `I` given by `q(g)`, then the coordinate representation formed with
`φ` and `ℓ` has uniform generator bound `r`. -/
theorem SubrepresentationsGeneratedByAtMost.wreathCoordinateRepresentation
    [Finite I] (φ : G →* WreathProduct D Q I) (ℓ : Representation k D k) (g : G) {r : ℕ}
    {s : Fin r → I} (hs : IsSeeds (MulAction.toPerm (φ g).right) s) :
    SubrepresentationsGeneratedByAtMost (Erdos1162.wreathCoordinateRepresentation φ ℓ) r :=
  SubrepresentationsGeneratedByAtMost.of_monomial _ g
    (fun _ => representation_apply_one_ne_zero ℓ _)
    (wreathCoordinateRepresentation_apply_eq_mul φ ℓ g) hs

/-- **Wreath coordinates, dual.** Let `I` be finite, `φ : G → W(D, Q, I)` a homomorphism, `ℓ` a
representation of `D` on the one-dimensional space `k` and `g ∈ G`. If `s 0, …, s (r - 1)` are
seeds for the permutation of `I` given by `q(g)`, then the dual of the coordinate representation
formed with `φ` and `ℓ` has uniform generator bound `r`. -/
theorem SubrepresentationsGeneratedByAtMost.dual_wreathCoordinateRepresentation
    [Finite I] (φ : G →* WreathProduct D Q I) (ℓ : Representation k D k) (g : G) {r : ℕ}
    {s : Fin r → I} (hs : IsSeeds (MulAction.toPerm (φ g).right) s) :
    SubrepresentationsGeneratedByAtMost (Erdos1162.wreathCoordinateRepresentation φ ℓ).dual r :=
  SubrepresentationsGeneratedByAtMost.dual_of_monomial _ g
    (fun _ => representation_apply_one_ne_zero ℓ _)
    (wreathCoordinateRepresentation_apply_eq_mul φ ℓ g) hs

end Erdos1162
