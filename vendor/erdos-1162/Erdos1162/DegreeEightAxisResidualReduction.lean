module

public import Erdos1162.DegreeEightShortAxisRecognition
public import Erdos1162.DegreeEightCentralCosetRows
public import Erdos1162.DegreeEightCyclicSourceMasks
public import Erdos1162.DegreeEightCriticalMask
public import Erdos1162.OddZeroDefectOrbitGeometry
public import Erdos1162.DegreeEightCharacterCosetRows
public import Erdos1162.BinaryCharacterAxisProof
public import Erdos1162.MatchedDihedralCarrierRecognition
public import Erdos1162.BinaryNoncriticalOrbitCoverage
public import Erdos1162.OddZeroDefectSingletonRow

/-!
# Residual axes of noncritical binary eight-point orbits

After the short, cyclic, central and critical cases are removed, 36 source and axis mask pairs
remain (`noncriticalEightAxisResidualMasks_length`). A group with a noncritical binary eight-point
orbit belongs to at least one of five families defined by a short, cyclic, central binary, binary
character or matched dihedral axis (`noncritical_binary_eight_axis_cases`). The family of groups
with such a noncritical orbit satisfies the even-degree polynomial forward bound
(`noncritical_binary_eight_even_polynomial`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.TreeSylowEight

def isCyclicEightSourceMask (m : Mask) : Bool :=
  cyclicEightSourceRows.any (fun r => r.1 == m)

def isCentralEightAxisMask (gm nm : Mask) : Bool :=
  centralCosetRows.any (fun r => (r.1 == gm) && (r.2.1 == nm))

/-- Residual normal axes after the short, cyclic, central, and critical
comparisons. -/
def noncriticalEightAxisResidualMasks : List (Mask × Mask) :=
  shortAxisResidualMasks.filter fun r =>
    !(r.1 == exceptionalSectionMask) &&
      !(isCyclicEightSourceMask r.1) && !(isCentralEightAxisMask r.1 r.2)

/-- The comparison families leave thirty-six literal normal-axis rows. -/
theorem noncriticalEightAxisResidualMasks_length :
    noncriticalEightAxisResidualMasks.length = 36 := by decide +kernel

/-- The short-axis certificate and the existing central, cyclic and
critical comparisons yield the remaining masks for the actual orbit. -/
theorem marked_noncritical_eight_axis_reduction {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    [hTrans : IsPretransitive U (Fin 8)] (hU : IsPGroup 2 U) (hu : InducesLocalAction H u U)
    {x : Fin n} (hx : x ∈ Set.range u) (hnCrit : ¬ HasEvenCriticalOrbitAt H x) :
    HasShortAxisEight H ∨ HasCyclicAxisTransitiveOrbit 8 H ∨ HasCentralBinaryAxisEight H ∨
      ∃ (p : Perm (Fin 8)) (G : Subgroup Element) (e : U ≃* G) (gm nm : Mask),
        (∀ k : U, elementPermutation (e k).val = MulAut.conj p k.val) ∧
        (gm,nm) ∈ noncriticalEightAxisResidualMasks ∧ Matches gm G ∧
        Matches nm (((localKernel H u U).map e.toMonoidHom).map G.subtype) := by
  rcases marked_eight_short_axis_or_residual H U u hU hu with h | ⟨p,G,e,gm,nm,he,hmasks,hgm,hnm⟩
  · exact Or.inl h
  right
  have hCrit : gm ≠ exceptionalSectionMask := by
    intro h
    exact hnCrit (critical_chart_of_exceptional_mask H U u hu e he (h ▸ hgm) hx)
  let : (localKernel H u U).Normal := hu.localKernel_normal
  by_cases hCyc : isCyclicEightSourceMask gm = true
  · obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hCyc
    have hEq' := beq_iff_eq.mp hEq
    exact Or.inl ⟨U,hTrans,u,hu,cyclicEightSourceRows_hasCyclicLocalAxis
      hu.localKernel_normal e hr (hEq'.symm ▸ hgm)⟩
  right
  by_cases hCentral : isCentralEightAxisMask gm nm = true
  · obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hCentral
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hEq
    exact Or.inl (centralCosetRows_hasCentralAxisEight H U u hu
      (localKernel H u U) rfl e hr ((beq_iff_eq.mp h₁).symm ▸ hgm) ((beq_iff_eq.mp h₂).symm ▸ hnm))
  right
  refine ⟨p,G,e,gm,nm,he,?_,hgm,hnm⟩
  apply List.mem_filter.mpr
  refine ⟨hmasks,?_⟩
  change (!(gm == exceptionalSectionMask) && !isCyclicEightSourceMask gm &&
    !isCentralEightAxisMask gm nm) = true
  have hCrit' : (gm == exceptionalSectionMask) = false :=
    Bool.eq_false_iff.mpr (fun h => hCrit (beq_iff_eq.mp h))
  rw [hCrit',Bool.eq_false_iff.mpr hCyc,Bool.eq_false_iff.mpr hCentral]
  rfl

end Erdos1162.TreeSylowEight

/-- info: 'Erdos1162.TreeSylowEight.marked_noncritical_eight_axis_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TreeSylowEight.marked_noncritical_eight_axis_reduction

namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem noncriticalEightAxisResidualMasks_covered :
    noncriticalEightAxisResidualMasks.all (fun p =>
      characterCosetRows.any (fun row => (row.1,row.2.1) == p) ||
      matchedDihedralCarrierAxes.contains p) = true := by
  decide +kernel

/-- Every actual noncritical binary eight-point axis is counted by one
of the five verified even families. -/
theorem noncritical_binary_eight_axis_cases {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasNoncriticalBinaryEightOrbit H) :
    HasShortAxisEight H ∨ HasCyclicAxisTransitiveOrbit 8 H ∨ HasCentralBinaryAxisEight H ∨
      HasBinaryCharacterAxisEight H ∨ HasMatchedDihedralAxisEight H := by
  obtain ⟨U,u,hTrans,hU,hu,x,hx,hCrit⟩ := h
  let := hTrans
  rcases marked_noncritical_eight_axis_reduction H U u hU hu hx hCrit with
    h | h | h | ⟨_,G,e,gm,nm,_,hMasks,hgm,hnm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  right
  right
  right
  let N := localKernel H u U
  let : N.Normal := hu.localKernel_normal
  have hCover := List.all_eq_true.mp noncriticalEightAxisResidualMasks_covered (gm,nm) hMasks
  rcases Bool.or_eq_true_iff.mp hCover with hChar | hCarrier
  · obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hChar
    have hp := beq_iff_eq.mp hEq
    have h1 : r.1 = gm := congrArg Prod.fst hp
    have h2 : r.2.1 = nm := congrArg Prod.snd hp
    exact Or.inl (characterCosetRows_hasBinaryCharacterAxisEight H U u hu N rfl hU e hr
      (h1.symm ▸ hgm) (h2.symm ▸ hnm))
  · exact Or.inr (hasMatchedDihedralAxisEight_of_carrier_axis H U u hu N rfl e
      (List.contains_iff_mem.mp hCarrier) hgm hnm)

end Erdos1162.TreeSylowEight

namespace Erdos1162

/-- The entire noncritical binary eight-point orbit family has an
unconditional polynomial forward bound at even ambient degrees. -/
theorem noncritical_binary_eight_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNoncriticalBinaryEightOrbit H) := by
  have hCyc : EvenFamilyPolynomialForwardBound (fun _ H => HasCyclicAxisTransitiveOrbit 8 H) :=
    (bounded_cyclic_axis_transitive_orbit_even_polynomial 9).mono
      (fun _ _ _ h => ⟨8,by decide,by decide,h⟩)
  exact (degree_eight_short_axis_even_polynomial.union
    (hCyc.union (central_binary_axis_eight_even_polynomial.union
      (binary_character_axis_eight_even_polynomial.union
        matched_dihedral_axis_eight_even_polynomial)))).mono
          (fun _ _ _ h => TreeSylowEight.noncritical_binary_eight_axis_cases h)

/-- The binary eight-point premise of the native sharp count follows from
the unconditional marked orbit row. -/
theorem native_binary_eight_remainder_even_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H ∧
      HasNoncriticalBinaryEightOrbit H ∧ ¬ HasShortAxisEight H ∧ ¬ HasCentralBinaryAxisEight H ∧
      ¬ HasBinaryCharacterAxisEight H ∧
      ¬ (∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H)) :=
  noncritical_binary_eight_even_polynomial.mono (fun _ _ _ h => h.2.1)

end Erdos1162

/-- info: 'Erdos1162.native_binary_eight_remainder_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.native_binary_eight_remainder_even_polynomial
