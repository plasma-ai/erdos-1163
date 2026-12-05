module

public import Erdos1162.WreathProduct
public import Erdos1162.WreathProductAction
public import Erdos1162.WreathProductMap
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Pi

/-!
# Coordinate representations of wreath actions

For `ρ : G → D ≀_I Q` and a representation `ℓ` of `D` on `V`, `wreathCoordinateRepresentation ρ ℓ`
acts on `I → V` by permuting the blocks and applying the local action at the destination block
(`wreathCoordinateRepresentation_single`). For finite `I`, `wreathCoordinateDualEquiv` identifies
its dual with the coordinate representation of the dual of `ℓ`. The homomorphism `wreathTopHom ρ` is
the top component `G → Q`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open WreathProduct

variable {G D Q I k V : Type*} [Group G] [Group D] [Group Q] [MulAction Q I]
  [Field k] [AddCommGroup V] [Module k V]

/-- The coordinate action combines the literal block permutation with the
local linear representation at the destination block. -/
def wreathCoordinateRepresentation (ρ : G →* WreathProduct D Q I)
    (ℓ : Representation k D V) : Representation k G (I → V) where
  toFun a := LinearMap.pi (fun i =>
    (ℓ ((ρ a).left i)).comp (LinearMap.proj ((ρ a).right⁻¹ • i)))
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change ℓ ((ρ 1).left i) (v ((ρ 1).right⁻¹ • i)) = v i
    simp only [map_one, SemidirectProduct.one_left, Pi.one_apply, SemidirectProduct.one_right,
      inv_one, one_smul]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    funext i
    change ℓ ((ρ (a*b)).left i) (v ((ρ (a*b)).right⁻¹ • i)) =
      ℓ ((ρ a).left i) (ℓ ((ρ b).left ((ρ a).right⁻¹ • i))
        (v ((ρ b).right⁻¹ • ((ρ a).right⁻¹ • i))))
    simp only [map_mul, mul_left_apply, SemidirectProduct.mul_right, mul_inv_rev, mul_smul]
    rfl

@[simp] theorem wreathCoordinateRepresentation_apply
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    (a : G) (v : I → V) (i : I) :
    wreathCoordinateRepresentation ρ ℓ a v i = ℓ ((ρ a).left i) (v ((ρ a).right⁻¹ • i)) := rfl

/-- A vector supported on one block is transported to the image block. -/
theorem wreathCoordinateRepresentation_single [DecidableEq I]
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    (a : G) (i : I) (v : V) :
    wreathCoordinateRepresentation ρ ℓ a (Pi.single i v) =
      Pi.single ((ρ a).right • i) (ℓ ((ρ a).left ((ρ a).right • i)) v) := by
  funext j
  rw [wreathCoordinateRepresentation_apply]
  by_cases hj : j = (ρ a).right • i
  · rw [hj, inv_smul_smul, Pi.single_eq_same, Pi.single_eq_same]
  · have hne : (ρ a).right⁻¹ • j ≠ i := by
      intro he
      apply hj
      rw [← he, smul_inv_smul]
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj, map_zero]

/-- The genuine dual of the coordinate product identifies with the product
of the local duals by evaluation on single-coordinate vectors. -/
noncomputable def wreathCoordinateDualEquiv [Fintype I] [DecidableEq I]
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V) :
    (wreathCoordinateRepresentation ρ ℓ).dual.Equiv (wreathCoordinateRepresentation ρ ℓ.dual) := by
  refine Representation.Equiv.mk (LinearMap.lsum k (fun _ : I => V) k).symm ?_
  intro g
  apply LinearMap.ext
  intro f
  funext i
  apply LinearMap.ext
  intro v
  change f (wreathCoordinateRepresentation ρ ℓ g⁻¹ (Pi.single i v)) =
    f (Pi.single ((ρ g).right⁻¹ • i) (ℓ (((ρ g).left i)⁻¹) v))
  rw [wreathCoordinateRepresentation_single]
  simp only [map_inv, SemidirectProduct.inv_right, inv_left_apply, smul_inv_smul]

/-- The top-coordinate permutation of a wreath action. -/
def wreathTopHom (ρ : G →* WreathProduct D Q I) : G →* Q where
  toFun a := (ρ a).right
  map_one' := by simp
  map_mul' a b := by simp

/-- info: 'Erdos1162.wreathCoordinateDualEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wreathCoordinateDualEquiv

end Erdos1162
