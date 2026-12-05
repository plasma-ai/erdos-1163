module

public import Erdos1162.ElementaryCompressionCoinduction
public import Erdos1162.ElementaryNormalModuleSpan
public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Normal generation of compression kernels via induction

A uniform generator bound for the subrepresentations of `σ` also bounds the generators of any
representation embedding equivariantly in `σ` (`generating_tuple_of_injective_intertwining`). Let a
finite group `A` embed in a wreath product with surjective, transitive top and with abelian local
and compression kernels killed by the same positive integer `p`. If every subrepresentation of the
representation induced from the local coordinate representation needs at most `n` generators, the
compression kernel needs at most `n` normal generators in `A`
(`elementary_compression_normalGen_le_of_induced_generators`).
-/

@[expose] public section

set_option autoImplicit false

open scoped IsMulCommutative MonoidAlgebra

namespace Erdos1162

/-- A uniform bound on generating tuples for subrepresentations of the
target gives the same bound on any representation embedded in it. -/
theorem generating_tuple_of_injective_intertwining
    {k G V W : Type} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) (n : ℕ)
    (hGen : ∀ T : Subrepresentation σ,
      ∃ v : Fin n → T.toRepresentation.asModule, Submodule.span k[G] (Set.range v) = ⊤) :
    ∃ v : Fin n → ρ.asModule, Submodule.span k[G] (Set.range v) = ⊤ := by
  let T := f.range
  let g : ρ.IntertwiningMap T.toRepresentation :=
    { toFun := fun v => ⟨f v, ⟨v,rfl⟩⟩
      map_add' := fun v w => Subtype.ext (f.map_add v w)
      map_smul' := fun r v => Subtype.ext (f.map_smul r v)
      isIntertwining' := by
        intro a
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact Representation.IntertwiningMap.isIntertwining ρ σ f a v }
  let l := (Rep.toModuleMonoidAlgebraMap (Rep.ofHom g)).hom
  have hinj : Function.Injective l := fun _ _ h => hf (congrArg Subtype.val h)
  have hsurj : Function.Surjective l := by
    rintro ⟨y,⟨x,rfl⟩⟩
    exact ⟨x,rfl⟩
  obtain ⟨v,hv⟩ := hGen T
  choose u hu using fun i => hsurj (v i)
  refine ⟨u,Submodule.map_injective_of_injective hinj ?_⟩
  have hcomp : l ∘ u = v := funext hu
  rw [Submodule.map_span, ← Set.range_comp, hcomp, hv, Submodule.map_top]
  exact (LinearMap.range_eq_top.mpr hsurj).symm

/-- Uniform generation for the induced representation bounds the normal
generation of the actual elementary compression kernel. -/
theorem elementary_compression_normalGen_le_of_induced_generators
    {A D D' Q I : Type} [Group A] [Finite A] [Group D] [Group D'] [Group Q]
    [MulAction Q I] [MulAction.IsPretransitive Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right)
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [NeZero p] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1)
    (i : I) (n : ℕ)
    (hGen : letI := zmodModule hLocal
      ∀ T : Subrepresentation
        (Representation.ind (compressionCoordinateStabilizer ρ i).subtype
          (elementaryCompressionStabilizerRep ρ φ hLocal i)),
        ∃ v : Fin n → T.toRepresentation.asModule,
          Submodule.span (ZMod p)[A] (Set.range v) = ⊤) :
    normalGenerationNumber ((WreathProduct.map φ).comp ρ).ker ≤ n := by
  let := zmodModule hLocal
  let := zmodModule hKernel
  obtain ⟨v,hv⟩ := generating_tuple_of_injective_intertwining
    (elementaryCompressionToInd ρ φ hLocal hKernel i).hom
    (elementaryCompressionToInd_injective ρ φ hLocal hKernel hρ hTop i) n hGen
  exact normalGen_le_of_elementary_group_algebra_span _ hKernel v hv

/-- info: 'Erdos1162.elementary_compression_normalGen_le_of_induced_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elementary_compression_normalGen_le_of_induced_generators

end Erdos1162
