module

public import Erdos1162.QuartetWreathChart
public import Erdos1162.WreathCoordinateRepresentation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Translation kernel and dual of quartet actions

For a transitive group with a minimal four-point block, `quartetTranslationKernel` is the kernel of
the wreath embedding followed by compression to the local pairing image.
`quartetTranslationCoordinates` embeds this kernel into the binary planes indexed by the blocks, and
`quartetTranslationKernelEquiv` identifies it with the additive group of
`quartetTranslationSubrepresentation`. Restriction gives a surjective intertwining map from the
product of the local duals onto the translation dual
(`quartetTranslationDualProjection_surjective`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- The correlated translation kernel of the original permutation group. -/
noncomputable abbrev quartetTranslationKernel :=
  ((WreathProduct.map (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict).comp
    (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _))).ker

/-- Each coordinate is the binary chart of the actual quartet pairing kernel. -/
noncomputable def quartetTranslationCoordinates :
    quartetTranslationKernel U hB hsize →* Multiplicative (blockSystem U B → QuartetBinaryPlane) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let ψ := quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
  let c (i : blockSystem U B) := ψ.toMonoidHom.comp (WreathProduct.kernelCoordinate ρ φ i)
  exact {
    toFun k := Multiplicative.ofAdd (fun i => (c i k).toAdd)
    map_one' := by
      apply Multiplicative.toAdd.injective
      funext i
      change (c i 1).toAdd = 0
      exact congrArg Multiplicative.toAdd (map_one (c i))
    map_mul' k l := by
      apply Multiplicative.toAdd.injective
      funext i
      change (c i (k*l)).toAdd = (c i k).toAdd + (c i l).toAdd
      exact congrArg Multiplicative.toAdd (map_mul (c i) k l) }

theorem quartetTranslationCoordinates_injective :
    Function.Injective (quartetTranslationCoordinates U hB hsize) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  intro a b h
  apply WreathProduct.pi_kernelCoordinate_injective
    (hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)) φ
  funext i
  apply (quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize).injective
  apply Multiplicative.toAdd.injective
  exact congrFun (congrArg Multiplicative.toAdd h) i

/-- The linear action on all translation coordinates, before imposing the
correlations present in the actual kernel. -/
noncomputable abbrev quartetPairingCoordinateRepresentation :=
  wreathCoordinateRepresentation (quartetPairingWreath U hB hsize)
    (quartetPairingRepresentation.comp
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)

/-- The actual joint coordinate image is a subrepresentation of the linear
translation coordinates. -/
noncomputable def quartetTranslationSubrepresentation :
    Subrepresentation (quartetPairingCoordinateRepresentation U hB hsize) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let e := quartetTranslationCoordinates U hB hsize
  let S : AddSubgroup (blockSystem U B → QuartetBinaryPlane) := e.range.toAddSubgroup
  refine ⟨AddSubgroup.toZModSubmodule 2 S,?_⟩
  intro g v hv
  change Multiplicative.ofAdd v ∈ e.range at hv
  obtain ⟨k,hk⟩ := hv
  have hkv : (e k).toAdd = v := congrArg Multiplicative.toAdd hk
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective _ g
  change Multiplicative.ofAdd (quartetPairingCoordinateRepresentation U hB hsize g v) ∈ e.range
  refine ⟨MulAut.conjNormal a k,?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  change (e (MulAut.conjNormal a k)).toAdd i = quartetPairingCoordinateRepresentation U hB hsize g v i
  rw [← ha, ← hkv, wreathCoordinateRepresentation_apply]
  exact quartet_original_kernel_coordinate_conj U hB hsize a i k

/-- The translation subspace represents the entire original correlated kernel. -/
noncomputable def quartetTranslationKernelEquiv :
    quartetTranslationKernel U hB hsize ≃*
      Multiplicative (quartetTranslationSubrepresentation U hB hsize).toSubmodule := by
  let e := quartetTranslationCoordinates U hB hsize
  let S := quartetTranslationSubrepresentation U hB hsize
  let f : quartetTranslationKernel U hB hsize →* Multiplicative S.toSubmodule := {
    toFun k := Multiplicative.ofAdd ⟨(e k).toAdd,⟨k,rfl⟩⟩
    map_one' := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (congrArg Multiplicative.toAdd (map_one e))
    map_mul' k l := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (congrArg Multiplicative.toAdd (map_mul e k l)) }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    apply quartetTranslationCoordinates_injective U hB hsize
    apply Multiplicative.toAdd.injective
    exact congrArg Subtype.val (congrArg Multiplicative.toAdd h)
  · intro v
    have hmem := v.toAdd.property
    change Multiplicative.ofAdd v.toAdd.val ∈ e.range at hmem
    obtain ⟨k,hk⟩ := hmem
    refine ⟨k,?_⟩
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (congrArg Multiplicative.toAdd hk)

/-- Restriction of linear functionals to the actual translation subspace. -/
noncomputable def quartetTranslationDualRestriction :
    (quartetPairingCoordinateRepresentation U hB hsize).dual.IntertwiningMap
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual where
  toLinearMap := (quartetTranslationSubrepresentation U hB hsize).toSubmodule.subtype.dualMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    rfl

theorem quartetTranslationDualRestriction_surjective :
    Function.Surjective (quartetTranslationDualRestriction U hB hsize) :=
  LinearMap.dualMap_surjective_of_injective Subtype.val_injective

/-- The product of the local dual fibres surjects onto the dual of the
actual correlated translation kernel. -/
noncomputable def quartetTranslationDualProjection [Fintype (blockSystem U B)]
    [DecidableEq (blockSystem U B)] :
    (wreathCoordinateRepresentation (quartetPairingWreath U hB hsize)
        (Representation.dual (quartetPairingRepresentation.comp
          (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype))).IntertwiningMap
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual :=
  (quartetTranslationDualRestriction U hB hsize).comp
    (wreathCoordinateDualEquiv (quartetPairingWreath U hB hsize)
      (quartetPairingRepresentation.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).symm.toIntertwiningMap

theorem quartetTranslationDualProjection_surjective [Fintype (blockSystem U B)]
    [DecidableEq (blockSystem U B)] :
    Function.Surjective (quartetTranslationDualProjection U hB hsize) :=
  (quartetTranslationDualRestriction_surjective U hB hsize).comp
    ((wreathCoordinateDualEquiv (quartetPairingWreath U hB hsize)
      (quartetPairingRepresentation.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).symm.toLinearEquiv.surjective)

/-- info: 'Erdos1162.quartetTranslationDualProjection_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartetTranslationDualProjection_surjective

end Erdos1162
