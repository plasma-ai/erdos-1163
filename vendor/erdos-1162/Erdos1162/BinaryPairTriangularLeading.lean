module

public import Erdos1162.TwoLayerChains
public import Erdos1162.PullbackDifferences
public import Erdos1162.TriangularCoordinateExistence
public import Erdos1162.TwoLayerCoordinateVectors
public import Erdos1162.BinaryMaximalLeadingWidth
import Mathlib.Tactic.Abel

/-!
# Triangular lifts shrinking leading monomials

For a lift of a permutation of the sixteen Boolean block labels, the shift difference on the two
polynomial layers equals the pullback difference, with an additional lower-layer term depending on
the upper layer (`pairPolynomialCoordinates_shift_sub_eq_pullbackDifference`). Triangular
coordinates supply a lift flipping each variable while fixing the earlier ones
(`exists_lift_triangularPermutation`). If a leading monomial occurs in the translate span of a
vector, every submonomial occurs as a leading monomial in the same layer of that span
(`exists_translate_hasLeading_of_support_subset`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth
open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- The error term of a pullback in the lower layer: multiply the permuted upper layer by the
offset function `c`, all in coefficient coordinates. -/
private def offsetTwist (c : Fin 16 → ZMod 2) (p : Equiv.Perm (Fin 16)) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  moebiusTransform ∘ₗ LinearMap.mulLeft (ZMod 2) c ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) p ∘ₗ moebiusTransform

/-- A lift of a point permutation `p` acts on both pair layers by the pullback difference of
`p`, up to an extra lower-layer term depending only on the upper layer. -/
theorem pairPolynomialCoordinates_shift_sub_eq_pullbackDifference
    (e : I ≃ Fin 16) (u : U) (p : Equiv.Perm (Fin 16))
    (hlift : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (p j)) (g : X → ZMod 2) :
    ∃ E : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2),
      F.pairPolynomialCoordinates e (shift u g - g) =
        (pullbackDifference p (F.pairPolynomialCoordinates e g).1 +
          E (F.pairPolynomialCoordinates e g).2,
          pullbackDifference p (F.pairPolynomialCoordinates e g).2) := by
  set lo := (F.pairValueCoordinates e g).1 with hlo
  set hi := (F.pairValueCoordinates e g).2 with hhi
  let c : Fin 16 → ZMod 2 := fun j => F.displacement u⁻¹ (e.symm j)
  let q := LinearMap.funLeft (ZMod 2) (ZMod 2) p
  have hval : F.pairValueCoordinates e (shift u g) = (q lo + c * q hi, q hi) := by
    rw [F.pairValueCoordinates_shift]
    apply Prod.ext <;> funext j <;> simp only [hlift] <;> rfl
  have hdiff : F.pairValueCoordinates e (shift u g - g) = (q lo + c * q hi - lo, q hi - hi) := by
    rw [map_sub, hval]
    rfl
  have hpoly : ∀ x, F.pairPolynomialCoordinates e x =
      (moebiusTransform (F.pairValueCoordinates e x).1, moebiusTransform (F.pairValueCoordinates e x).2) :=
    fun _ => rfl
  have hpb : ∀ y, pullbackDifference p y = moebiusTransform (q (moebiusTransform y) - moebiusTransform y) := fun _ => rfl
  have htw : ∀ y, offsetTwist c p y = moebiusTransform (c * q (moebiusTransform y)) := fun _ => rfl
  refine ⟨offsetTwist c p, ?_⟩
  rw [hpoly, hpoly, hdiff, hpb, hpb, htw, ← hlo, ← hhi, moebiusTransform_involutive, moebiusTransform_involutive,
    ← map_add]
  refine Prod.ext ?_ rfl
  show moebiusTransform (q lo + c * q hi - lo) = moebiusTransform (q lo - lo + c * q hi)
  rw [add_sub_right_comm]

/-- A lift of a triangular permutation fixing the lower flips of `i` removes `i` from a leading
monomial in either layer. -/
theorem hasLeading_stackedPairCoordinates_shift_sub_of_triangular
    (e : I ≃ Fin 16) (u : U) (p : Equiv.Perm (Fin 16))
    (hlift : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (p j))
    (htri : IsTriangular p) (i : Fin 4) (hfix : IsLowerFixingFlip p i)
    (w : X → ZMod 2) (a : Fin 16) (hia : i ∈ digitSet a) (upper : Bool)
    (hlead : IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w
      (if upper then Fin.natAdd 16 a else Fin.castAdd 16 a)) :
    IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap
      (shift u w - w)
      (if upper then Fin.natAdd 16 (digitErase a i) else
        Fin.castAdd 16 (digitErase a i)) := by
  obtain ⟨E, hE⟩ := F.pairPolynomialCoordinates_shift_sub_eq_pullbackDifference e u p hlift w
  set z := (F.pairPolynomialCoordinates e w).1
  set s := (F.pairPolynomialCoordinates e w).2
  have hrow : IsLeadingPosition (Fin.append z s)
      (if upper then Fin.natAdd 16 a else Fin.castAdd 16 a) := hlead
  show IsLeadingPosition
    (stackingEquiv (F.pairPolynomialCoordinates e (shift u w - w))) _
  rw [hE]
  cases upper with
  | false =>
    obtain ⟨hz, hs⟩ := isLeadingPosition_append_castAdd_iff.mp hrow
    refine isLeadingPosition_append_castAdd_iff.mpr ⟨?_, ?_⟩
    · rw [hs, map_zero, add_zero]
      exact isLeadingPosition_pullbackDifference htri hfix hz hia
    · change pullbackDifference p s = 0
      rw [hs, map_zero]
  | true =>
    refine isLeadingPosition_append_natAdd_iff.mpr ?_
    exact isLeadingPosition_pullbackDifference htri hfix
      (isLeadingPosition_append_natAdd_iff.mp hrow) hia

/-- Each coordinate `i` has a lift whose action on the Boolean labels is triangular and flips
`i` while fixing the earlier coordinates. -/
theorem exists_lift_triangularPermutation (T : TriangularCoordinates F.blockPerm.range I 4)
    (i : Fin 4) : ∃ (u : U) (p : Equiv.Perm (Fin 16)),
      (∀ j, F.blockPerm u⁻¹ (T.labelEquiv.symm j) = T.labelEquiv.symm (p j)) ∧
        IsTriangular p ∧ IsLowerFixingFlip p i := by
  obtain ⟨t, ht⟩ := T.exists_isLowerFixingFlip_labelPerm i
  obtain ⟨v, hv⟩ := F.blockPerm.rangeRestrict_surjective t
  refine ⟨v⁻¹, T.labelPerm t, fun j => ?_,
    T.isTriangular_labelPerm t, ht⟩
  have htop : F.blockPerm v⁻¹⁻¹ = (t : Equiv.Perm I) := by
    rw [inv_inv]
    exact congrArg Subtype.val hv
  rw [htop, TriangularCoordinates.labelEquiv_symm_labelPerm]
  rfl

/-- On the top level, a lift of a triangular flip removes a variable from a leading mask. -/
theorem exists_hasLeading_ungraded_shift_sub_removeIndex
    (T : TriangularCoordinates F.blockPerm.range I 4)
    (i : Fin 4) (w : I → ZMod 2) (a : Fin 16)
    (hlead : IsLeadingCoordinate
      (ungradedCoordinates T.labelEquiv) w a)
    (hia : i ∈ digitSet a) :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    ∃ u : U, IsLeadingCoordinate
      (ungradedCoordinates T.labelEquiv) (shift u w - w) (digitErase a i) := by
  intro act
  obtain ⟨u, p, hlift, htri, hfix⟩ := F.exists_lift_triangularPermutation T i
  refine ⟨u, ?_⟩
  have hrow : ungradedCoordinates T.labelEquiv (shift u w - w) =
      pullbackDifference p (ungradedCoordinates T.labelEquiv w) := by
    have hw : moebiusTransform (ungradedCoordinates T.labelEquiv w) =
        fun y => w (T.labelEquiv.symm y) :=
      moebiusTransform_involutive _
    rw [pullbackDifference_apply, hw]
    change moebiusTransform (fun x => (shift u w - w) (T.labelEquiv.symm x)) = _
    refine congrArg moebiusTransform (funext fun x => ?_)
    change w (F.blockPerm u⁻¹ (T.labelEquiv.symm x)) - w (T.labelEquiv.symm x) = _
    rw [hlift]
  show IsLeadingPosition
    (ungradedCoordinates T.labelEquiv (shift u w - w)) _
  rw [hrow]
  exact isLeadingPosition_pullbackDifference htri hfix hlead hia

/-- Within the translates of `v`, a leading monomial can be shrunk to any submonomial in the same
layer. -/
theorem exists_translate_hasLeading_of_support_subset
    (T : TriangularCoordinates F.blockPerm.range I 4)
    (v w : X → ZMod 2) (hw : w ∈ translateSpan U v) (ℓ : Layer) (a b : Fin 16)
    (hba : digitSet b ⊆ digitSet a)
    (hlead : IsLeadingCoordinate
      (F.twoLayerCoordinateVector T.labelEquiv).toLinearMap w (TwoLayerMonomial.positionEquiv (ℓ, a))) :
    ∃ w' ∈ translateSpan U v, IsLeadingCoordinate
      (F.twoLayerCoordinateVector T.labelEquiv).toLinearMap w' (TwoLayerMonomial.positionEquiv (ℓ, b)) := by
  induction a using WellFoundedLT.induction generalizing w with
  | ind a ih =>
    by_cases hab : b = a
    · exact ⟨w, hw, hab ▸ hlead⟩
    · obtain ⟨i, hia, hlt, hsub⟩ := exists_removal_between a b hba hab
      obtain ⟨u, p, hlift, htri, hfix⟩ := F.exists_lift_triangularPermutation T i
      have hstep : IsLeadingCoordinate (F.twoLayerCoordinateVector T.labelEquiv).toLinearMap
          (shift u w - w) (TwoLayerMonomial.positionEquiv (ℓ, digitErase a i)) := by
        cases ℓ with
        | lower =>
          exact F.hasLeading_stackedPairCoordinates_shift_sub_of_triangular _ u p hlift htri i hfix
            w a hia false hlead
        | upper =>
          exact F.hasLeading_stackedPairCoordinates_shift_sub_of_triangular _ u p hlift htri i hfix
            w a hia true hlead
      exact ih (digitErase a i) hlt (shift u w - w) (shift_sub_mem_translateSpan U v u hw) hsub hstep

end Erdos1162.CyclicBlockCoordinates
