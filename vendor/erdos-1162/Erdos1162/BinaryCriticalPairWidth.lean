module

public import Erdos1162.BinaryHeadFourChainCertificate
public import Erdos1162.BinaryPairExtraShear
public import Erdos1162.BinaryPairFiveLeadingShears
public import Erdos1162.BinaryRankedLeadingChains

/-!
# Generation width from ranked pair-word certificates

`generated_of_ranked_pair_words` treats an action of `U` on 32 points arranged in sixteen pairs.
Assume the four block translations and extra shear lift to `U`, each listed shear occurs as a
leading position of a kernel displacement, and the certificate reaches every position of the same
colour and at least the starting rank. With `k` colours, each `U`-stable subspace of the binary
permutation module on the 32 points is spanned by the `U`-translates of at most `k` vectors.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm
open BinaryHeadFourChainCertificate
open BinaryMaximalLeadingWidth BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- Replay an ordered leading-word certificate on the original pair
action, keeping the offsets of all original lifts. -/
theorem generated_of_ranked_pair_words {n k : ℕ} (e : I ≃ Fin 16)
    (shears : Fin n → Fin 16) (colour : Fin 32 → Fin k) (rank : Fin 32 → ℕ)
    (hwords : ∀ a b : Fin 32, rank a ≤ rank b → colour a = colour b →
      ∃ ops : List (Op n), runSteps (step shears) ops a = some b)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hextra : ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (AlgebraicNormalForm.shear j))
    (hshears : ∀ j : Fin n, ∃ u : F.blockKernel, IsLeadingPosition
      (ungradedCoordinates e (F.displacement u)) (shears j))
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M k := by
  let C := (F.twoLayerCoordinateVector e).toLinearMap
  have hstep (op : Op n) (a b : TwoLayerMonomial) (hab : shearLabelStep shears op a = some b)
      (w : X → ZMod 2) (hw : IsLeadingCoordinate C w (TwoLayerMonomial.positionEquiv a)) :
      ∃ u : U, IsLeadingCoordinate C (shift u w - w) (TwoLayerMonomial.positionEquiv b) := by
    rcases a with ⟨l, a⟩
    cases op with
    | derivative i =>
      rw [shearLabelStep_derivative] at hab
      split_ifs at hab with hi
      have he : (l, digitErase a i) = b := Option.some.inj hab
      subst b
      obtain ⟨u, hu⟩ := htranslations i
      exact ⟨u, F.isLeadingCoordinate_shift_sub e hu hi hw⟩
    | extra =>
      rw [shearLabelStep_extra] at hab
      split_ifs at hab with hi
      have he : (l, shearTarget a) = b := Option.some.inj hab
      subst b
      obtain ⟨u, hu⟩ := hextra
      have h := zero_mem_digitSet_and_three_notMem_digitSet_iff.mp hi
      refine ⟨u, ?_⟩
      cases l
      · exact F.pair_hasLeading_shift_sub_extra e u hu w a false hw h.1 h.2
      · exact F.pair_hasLeading_shift_sub_extra e u hu w a true hw h.1 h.2
    | shear k =>
      rw [shearLabelStep_shear] at hab
      split_ifs at hab with hi
      obtain ⟨rfl, hdisj⟩ := hi
      have he : ((.lower : Layer), digitUnion (shears k) a) = b := Option.some.inj hab
      subst b
      obtain ⟨u, hu⟩ := hshears k
      exact ⟨u.val⁻¹, F.hasLeading_stackedPairCoordinates_shift_sub_of_ker e u w (shears k) a hu hdisj hw⟩
  have hindexed (op : Op n) (a b : Fin 32) (hab : step shears op a = some b)
      (w : X → ZMod 2) (hw : IsLeadingCoordinate C w a) :
      ∃ u : U, IsLeadingCoordinate C (shift u w - w) b := by
    obtain ⟨a, rfl⟩ := TwoLayerMonomial.positionEquiv.surjective a
    rw [step_index] at hab
    cases hs : shearLabelStep shears op a with
    | none => simp [hs] at hab
    | some m =>
      have he : TwoLayerMonomial.positionEquiv m = b := Option.some.inj (by simpa only [hs, Option.map_some] using hab)
      obtain ⟨u, hu⟩ := hstep op a m hs w hw
      exact ⟨u, he ▸ hu⟩
  have hpath (v : X → ZMod 2) (ops : List (Op n)) (a b : Fin 32)
      (hab : runSteps (step shears) ops a = some b)
      (w : X → ZMod 2) (hw : w ∈ translateSpan U v) (ha : IsLeadingCoordinate C w a) :
      ∃ w' ∈ translateSpan U v, IsLeadingCoordinate C w' b := by
    induction ops generalizing a w with
    | nil =>
      have he : a = b := Option.some.inj hab
      exact ⟨w, hw, he ▸ ha⟩
    | cons op ops ih =>
      cases hs : step shears op a with
      | none => simp [runSteps, hs] at hab
      | some m =>
        have hrest : runSteps (step shears) ops m = some b := by
          simpa only [runSteps, hs, Option.bind_some] using hab
        obtain ⟨u, hu⟩ := hindexed op a m hs w ha
        exact ih m hrest (shift u w - w) (shift_sub_mem_translateSpan U v u hw) hu
  apply generated_of_ranked_leading_chains U M hM C (F.twoLayerCoordinateVector e).injective
    colour rank
  intro v _ a b hrank hcolour hv
  obtain ⟨ops, hops⟩ := hwords a b hrank hcolour
  exact hpath v ops a b hops v (mem_translateSpan_self U v) hv

end Erdos1162.CyclicBlockCoordinates
