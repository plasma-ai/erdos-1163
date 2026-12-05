module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Induced
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

/-!
# Induced local duals cover the dual of coinduction

For a subgroup `H` of `G` and a representation `ρ` of `H` over a field, evaluation at the identity
gives an intertwining map `inducedDualToCoinducedDual` from the induction of the dual of `ρ` to the
dual of the coinduction of `ρ`, pairing the generator at `g` with evaluation at `g`. When `G` is
finite this map is surjective (`inducedDualToCoinducedDual_surjective`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

universe u

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (H : Subgroup G) (ρ : Representation k H V)

/-- Evaluation at the identity pairs a local dual vector with coinduction.
The pairing intertwines the local action with the restricted dual action. -/
def coinducedLocalDualEvaluation :
    ρ.dual.IntertwiningMap ((Representation.coind H.subtype ρ).dual.comp H.subtype) where
  toFun l := l.comp ((LinearMap.proj (1 : G)).comp (Representation.coindV H.subtype ρ).subtype)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  isIntertwining' h := by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro f
    change l (ρ h⁻¹ (f.val 1)) = l (f.val (1 * (h : G)⁻¹))
    rw [one_mul]
    have hf := f.property h⁻¹ 1
    change f.val ((h : G)⁻¹ * 1) = ρ h⁻¹ (f.val 1) at hf
    rw [mul_one] at hf
    rw [hf]

/-- Induction of the local dual maps to the dual of coinduction by the
equivariant extension of evaluation at the identity. -/
noncomputable def inducedDualToCoinducedDual :
    (Representation.ind H.subtype ρ.dual).IntertwiningMap (Representation.coind H.subtype ρ).dual :=
  ((Rep.indResHomEquiv H.subtype (Rep.of ρ.dual)
    (Rep.of (Representation.coind H.subtype ρ).dual)).symm (Rep.ofHom (coinducedLocalDualEvaluation H ρ))).hom

/-- The induced map pairs the generator at g with evaluation at g. -/
@[simp]
theorem inducedDualToCoinducedDual_mk (g : G) (l : Module.Dual k V)
    (f : Representation.coindV H.subtype ρ) :
    inducedDualToCoinducedDual H ρ (Representation.IndV.mk H.subtype ρ.dual g l) f = l (f.val g) := by
  let e := Rep.indResHomEquiv H.subtype (Rep.of ρ.dual)
    (Rep.of (Representation.coind H.subtype ρ).dual)
  have he := e.apply_symm_apply (Rep.ofHom (coinducedLocalDualEvaluation H ρ))
  have h₁ := congrArg (fun z => z.hom l) he
  change inducedDualToCoinducedDual H ρ (Representation.IndV.mk H.subtype ρ.dual 1 l) =
    coinducedLocalDualEvaluation H ρ l at h₁
  have hg : Representation.ind H.subtype ρ.dual g⁻¹
      (Representation.IndV.mk H.subtype ρ.dual 1 l) =
      Representation.IndV.mk H.subtype ρ.dual g l := by
    rw [Representation.ind_mk, inv_inv, one_mul]
  rw [← hg, Representation.IntertwiningMap.isIntertwining, h₁]
  change l (f.val (1 * (g⁻¹)⁻¹)) = l (f.val g)
  rw [inv_inv, one_mul]

/-- Over a field, the linear dual of coinduction from a subgroup of a
finite group is covered by induction of the local linear dual. -/
theorem inducedDualToCoinducedDual_surjective [Finite G] :
    Function.Surjective (inducedDualToCoinducedDual H ρ) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  intro l
  obtain ⟨L,hL⟩ := LinearMap.exists_extend l
  refine ⟨∑ g : G, Representation.IndV.mk H.subtype ρ.dual g
    (L.comp (LinearMap.single k (fun _ : G => V) g)), ?_⟩
  apply LinearMap.ext
  intro f
  rw [map_sum, LinearMap.sum_apply]
  calc
    _ = ∑ g : G, L (Pi.single g (f.val g)) := by
      apply Finset.sum_congr rfl
      intro g _
      exact inducedDualToCoinducedDual_mk H ρ g (L.comp (LinearMap.single k (fun _ : G => V) g)) f
    _ = L f.val := by rw [← map_sum, LinearMap.sum_single_apply]
    _ = l f := LinearMap.congr_fun hL f

/-- info: 'Erdos1162.inducedDualToCoinducedDual_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inducedDualToCoinducedDual_surjective

end Erdos1162
