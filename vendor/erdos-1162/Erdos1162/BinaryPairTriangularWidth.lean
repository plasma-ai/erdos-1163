module

public import Erdos1162.ShearFamilies
public import Erdos1162.BinaryPairFiveLeadingShears
public import Erdos1162.BinaryPairTriangularLeading

/-!
# Generator bound from a triangular chain certificate

For pair coordinates with triangular coordinates on sixteen Boolean block labels, assign the
thirty-two two-layer monomials to `k` chains. Suppose every move from a position to an earlier or
equal position in its chain is a raising move for a shear family `A`, and kernel flips realize every
leading mask in `A`. Then each invariant subspace of the binary permutation module on the points is
spanned by translates of at most `k` vectors (`generated_of_triangular_leading_shears`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth
open AlgebraicNormalForm (digitSDiff)
open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- An ordered chain certificate gives a generator bound when its
cross-layer moves have actual kernel shears with the required leading masks. -/
theorem generated_of_triangular_leading_shears {k : ℕ}
    (T : TriangularCoordinates F.blockPerm.range I 4)
    (A : Finset (Finset (Fin 4))) (chain : Fin 32 → Fin k)
    (hchain : ∀ a b : TwoLayerMonomial, TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a →
      chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) → RaisingRelation A a b)
    (hshears : ∀ c : Fin 16, digitSet c ∈ A →
      ∃ u : F.blockKernel, IsLeadingPosition
        (ungradedCoordinates T.labelEquiv (F.displacement u)) c)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M k := by
  let e := T.labelEquiv
  let C := (F.twoLayerCoordinateVector e).toLinearMap
  apply generated_of_leading_chains U M hM C (F.twoLayerCoordinateVector e).injective chain
  intro v _ a b hba hsame hv
  obtain ⟨⟨l, a⟩, rfl⟩ := TwoLayerMonomial.positionEquiv.surjective a
  obtain ⟨⟨r, b⟩, rfl⟩ := TwoLayerMonomial.positionEquiv.surjective b
  have hr := hchain (l, a) (r, b) hba hsame
  have hvspan := mem_translateSpan_self U v
  cases l
  · cases r
    · change digitSet b ⊆ digitSet a at hr
      exact F.exists_translate_hasLeading_of_support_subset T v v hvspan .lower a b hr hv
    · exact (not_raisingRelation_lower_upper hr).elim
  · cases r
    · change digitSet b \ digitSet a ∈ A at hr
      let c := digitSDiff b a
      have hc : digitSet c = digitSet b \ digitSet a := digitSet_digitSDiff b a
      obtain ⟨u, hu⟩ := hshears c (hc.symm ▸ hr)
      have hdisj : Disjoint (digitSet c) (digitSet a) := by
        rw [hc]
        exact Finset.sdiff_disjoint
      have hlead : IsLeadingCoordinate C (shift (u.val⁻¹) v - v) (TwoLayerMonomial.positionEquiv (.lower, digitUnion c a)) :=
        F.hasLeading_stackedPairCoordinates_shift_sub_of_ker e u v c a hu hdisj hv
      have hb : digitSet b ⊆ digitSet (digitUnion c a) := by
        rw [digitSet_digitUnion, hc]
        intro j hj
        by_cases hja : j ∈ digitSet a
        · exact Finset.mem_union_right _ hja
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hja⟩)
      exact F.exists_translate_hasLeading_of_support_subset T v _ (shift_sub_mem_translateSpan U v _ hvspan)
        .lower (digitUnion c a) b hb hlead
    · change digitSet b ⊆ digitSet a at hr
      exact F.exists_translate_hasLeading_of_support_subset T v v hvspan .upper a b hr hv

end Erdos1162.CyclicBlockCoordinates
