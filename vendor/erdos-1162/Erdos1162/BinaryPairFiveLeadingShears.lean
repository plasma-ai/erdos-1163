module

public import Erdos1162.TwoLayerChains
public import Erdos1162.LeadingMonomials
public import Erdos1162.TwoLayerCoordinateVectors
public import Erdos1162.BinaryLeadingWidth

/-!
# Six seeds from five quadratic leading shears

In pair coordinates on sixteen Boolean block labels, a kernel flip with leading support `d` gives a
shift difference taking an upper-layer leading support `a` disjoint from `d` to lower-layer support
`d ∪ a`. Suppose all four translations lift and the kernel realizes every leading support in
`quadraticShearFamily Q` for some two-element set `Q`. Every invariant subspace of the binary
permutation module on the points is spanned by translates of at most six vectors
(`generated_six_of_leading_shears_except`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm
open AlgebraicNormalForm (TwoLayerMove)
open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- A kernel element whose bit function has leading monomial `d` carries an upper-layer leading
monomial `a`, disjoint from `d`, to the lower-layer monomial `d ∪ a`. -/
theorem hasLeading_stackedPairCoordinates_shift_sub_of_ker (e : I ≃ Fin 16)
    (κ : F.blockKernel) (w : X → ZMod 2) (d a : Fin 16)
    (hκ : IsLeadingPosition (moebiusTransform fun j => F.displacement κ (e.symm j)) d)
    (hda : Disjoint (digitSet d) (digitSet a))
    (hlead : IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w (Fin.natAdd 16 a)) :
    IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap (shift (κ.val⁻¹) w - w)
      (Fin.castAdd 16 (digitUnion d a)) := by
  set z := (F.pairPolynomialCoordinates e w).1
  set s := (F.pairPolynomialCoordinates e w).2
  have hs : IsLeadingPosition s a :=
    isLeadingPosition_append_natAdd_iff.mp hlead
  have hprod := isLeadingPosition_coeffMul hκ hs hda
  show IsLeadingPosition
    (stackingEquiv (F.pairPolynomialCoordinates e (shift κ.val⁻¹ w - w))) _
  rw [F.pairPolynomialCoordinates_shift_sub_kernel_function e κ w, stackingEquiv_apply]
  refine isLeadingPosition_append_castAdd_iff.mpr ⟨?_, rfl⟩
  rwa [coeffMul_apply, moebiusTransform_involutive, digitUnion_comm] at hprod

/-- With one of the six quadratic shears excluded, translation lifts for all four coordinates and
kernel elements with every remaining allowed leading monomial give generation from six seeds. -/
theorem generated_six_of_leading_shears_except (e : I ≃ Fin 16) (Q : Finset (Fin 4))
    (hQ : Q.card = 2)
    (hflip : ∀ i : Fin 4, ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hshear : ∀ b : Fin 16, digitSet b ∈ quadraticShearFamily Q →
      ∃ κ : F.blockKernel,
        IsLeadingPosition (moebiusTransform fun j => F.displacement κ (e.symm j)) b)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  let C := (F.twoLayerCoordinateVector e).toLinearMap
  have hwalk : ∀ (v : X → ZMod 2) (word : List TwoLayerMove) (A B : TwoLayerMonomial),
      TwoLayerMove.runWord (quadraticShearFamily Q) word A = some B →
      ∀ w ∈ translateSpan U v, IsLeadingCoordinate C w (TwoLayerMonomial.positionEquiv A) →
        ∃ w' ∈ translateSpan U v, IsLeadingCoordinate C w' (TwoLayerMonomial.positionEquiv B) := by
    intro v word
    induction word with
    | nil =>
      intro A B hrun w hw hlead
      cases Option.some.inj hrun
      exact ⟨w, hw, hlead⟩
    | cons op rest ih =>
      rintro ⟨layer, a⟩ B hrun w hw hlead
      obtain ⟨A', hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      suffices hnext : ∃ w₁ ∈ translateSpan U v, IsLeadingCoordinate C w₁ (TwoLayerMonomial.positionEquiv A') by
        obtain ⟨w₁, hw₁, hlead₁⟩ := hnext
        exact ih A' B hrest w₁ hw₁ hlead₁
      cases op with
      | deletion i =>
        rw [TwoLayerMove.result_deletion] at hstep
        split_ifs at hstep with hi
        cases Option.some.inj hstep
        obtain ⟨u, hu⟩ := hflip i
        exact ⟨shift u w - w, shift_sub_mem_translateSpan U v u hw,
          F.isLeadingCoordinate_shift_sub e hu hi hlead⟩
      | shear b =>
        rw [TwoLayerMove.result_shear] at hstep
        split_ifs at hstep with hcond
        cases Option.some.inj hstep
        obtain ⟨hupper, hallowed, hdisj⟩ := hcond
        obtain ⟨κ, hκ⟩ := hshear b hallowed
        subst hupper
        rw [digitUnion_comm]
        exact ⟨shift κ.val⁻¹ w - w, shift_sub_mem_translateSpan U v _ hw,
          F.hasLeading_stackedPairCoordinates_shift_sub_of_ker e κ w b a hκ hdisj hlead⟩
  refine generated_of_leading_chains U M hM C (F.twoLayerCoordinateVector e).injective
    (fun p => quadraticChain Q (TwoLayerMonomial.positionEquiv.symm p)) ?_
  intro v _ a b hba hchain hlead
  have hle : TwoLayerMonomial.positionEquiv (TwoLayerMonomial.positionEquiv.symm b) ≤ TwoLayerMonomial.positionEquiv (TwoLayerMonomial.positionEquiv.symm a) := by
    rwa [TwoLayerMonomial.positionEquiv.apply_symm_apply, TwoLayerMonomial.positionEquiv.apply_symm_apply]
  have hraise := raisingRelation_of_quadraticChain_eq hQ hchain hle
  rw [← TwoLayerMonomial.positionEquiv.apply_symm_apply a] at hlead
  have h := hwalk v _ _ _ (RaisingRelation.runWord_raisingWord hraise) v
    (mem_translateSpan_self U v) hlead
  rwa [TwoLayerMonomial.positionEquiv.apply_symm_apply] at h

end Erdos1162.CyclicBlockCoordinates
