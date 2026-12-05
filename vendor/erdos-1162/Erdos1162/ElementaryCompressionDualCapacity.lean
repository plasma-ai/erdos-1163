module

public import Erdos1162.ElementaryCompressionCoinduction
public import Erdos1162.InducedCoinducedDual
public import Erdos1162.RepresentationGeneratorCapacity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod

/-!
# Dual generator capacity of elementary compression kernels

`intertwiningTranspose` sends an intertwining map to a map between dual representations in the
reverse direction. For an injective wreath embedding with surjective, transitive top and elementary
abelian local and compression kernels over the same prime field, the dual of the coinduced chart
maps equivariantly onto the compression kernel dual
(`elementaryCompressionCoindDualToKernelDual_surjective`). A uniform generator bound for
subrepresentations of the dual of the coinduced representation therefore transfers to the kernel
dual, as does a bound for the representation induced from the local dual when the ambient group is
finite.
-/

@[expose] public section

set_option autoImplicit false

open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

/-- The transpose `f* : W* → V*`, `φ ↦ φ ∘ f`, of an intertwining map `f` from `ρ` to `σ` is
an intertwining map from the dual of `σ` to the dual of `ρ`. Its linear map is `f.dualMap`. -/
def intertwiningTranspose {k G V W : Type*} [CommSemiring k] [Group G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (f : ρ.IntertwiningMap σ) : σ.dual.IntertwiningMap ρ.dual where
  toLinearMap := f.toLinearMap.dualMap
  isIntertwining' g := by
    ext l v
    change l (σ g⁻¹ (f v)) = l (f (ρ g⁻¹ v))
    rw [f.isIntertwining]

/-- Dualizing the actual coordinate embedding gives an equivariant
surjection onto the dual of the original compression kernel. -/
def elementaryCompressionCoindDualToKernelDual
    {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (i : I) :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    (Representation.coind (compressionCoordinateStabilizer ρ i).subtype
      (elementaryCompressionStabilizerRep ρ φ hLocal i)).dual.IntertwiningMap
      (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual := by
  letI := zmodModule hLocal
  letI := zmodModule hKernel
  exact intertwiningTranspose (elementaryCompressionToCoind ρ φ hLocal hKernel i)

/-- The dual of a faithful coordinate embedding is surjective over the
prime field. -/
theorem elementaryCompressionCoindDualToKernelDual_surjective
    {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    [MulAction.IsPretransitive Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right)
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (i : I) :
    Function.Surjective (elementaryCompressionCoindDualToKernelDual ρ φ hLocal hKernel i) := by
  let := zmodModule hLocal
  let := zmodModule hKernel
  let f := elementaryCompressionToCoind ρ φ hLocal hKernel i
  have hf : Function.Injective f.toLinearMap :=
    elementaryCompressionToCoind_injective ρ φ hLocal hKernel hρ hTop i
  change Function.Surjective f.toLinearMap.dualMap
  exact LinearMap.dualMap_surjective_of_injective hf

/-- Uniform generation on the coinduced dual supplies uniform generation on
the actual elementary kernel dual, including every invariant subspace. -/
theorem elementary_compression_dual_uniform_of_coinduced_dual
    {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    [MulAction.IsPretransitive Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right)
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (i : I) (n : ℕ)
    (hGen : letI := zmodModule hLocal
      SubrepresentationsGeneratedByAtMost
        (Representation.coind (compressionCoordinateStabilizer ρ i).subtype
          (elementaryCompressionStabilizerRep ρ φ hLocal i)).dual n) :
    letI := zmodModule hKernel
    SubrepresentationsGeneratedByAtMost (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual n := by
  let := zmodModule hLocal
  let := zmodModule hKernel
  exact hGen.of_surjective_intertwining (elementaryCompressionCoindDualToKernelDual ρ φ hLocal hKernel i)
    (elementaryCompressionCoindDualToKernelDual_surjective ρ φ hρ hTop hLocal hKernel i)

/-- Generators for subrepresentations induced from the local dual give
the uniform bound on the actual compression kernel dual. -/
theorem elementary_compression_dual_uniform_of_induced_dual
    {A D D' Q I : Type} [Group A] [Finite A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    [MulAction.IsPretransitive Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right)
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (i : I) (n : ℕ)
    (hGen : letI := zmodModule hLocal
      SubrepresentationsGeneratedByAtMost
        (Representation.ind (compressionCoordinateStabilizer ρ i).subtype
          (elementaryCompressionStabilizerRep ρ φ hLocal i).dual) n) :
    letI := zmodModule hKernel
    SubrepresentationsGeneratedByAtMost (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual n := by
  let := zmodModule hLocal
  let H := compressionCoordinateStabilizer ρ i
  let σ := elementaryCompressionStabilizerRep ρ φ hLocal i
  exact elementary_compression_dual_uniform_of_coinduced_dual ρ φ hρ hTop hLocal hKernel i n
    (hGen.of_surjective_intertwining (inducedDualToCoinducedDual H σ) (inducedDualToCoinducedDual_surjective H σ))

/-- info: 'Erdos1162.elementary_compression_dual_uniform_of_induced_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elementary_compression_dual_uniform_of_induced_dual

end Erdos1162
