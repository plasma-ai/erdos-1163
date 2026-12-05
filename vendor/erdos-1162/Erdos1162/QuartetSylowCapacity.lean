module

public import Erdos1162.QuartetThreeBlockCore
public import Erdos1162.QuartetTranslationDual
public import Erdos1162.SylowBlockOrbits
public import Erdos1162.WreathOrbitGenerators

/-!
# Sylow capacity of the quartet translation dual

Let `U` be transitive with a minimal block `B` of size four, and let `s` be the number of translates
of `B`. If `3^e ∣ s` and the cubic core is nontrivial,
`quartet_translation_dual_uniform_of_cubic_core` shows that every subrepresentation of the
translation dual needs at most `s/3^e` generators. For `s = 3`,
`three_quartet_translation_dual_uniform` gives the one-generator bound for every such `U`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- The actual correlated translation dual is generated on each invariant
subspace by at most one vector per Sylow block orbit. -/
theorem quartet_translation_dual_uniform_of_cubic_core {e : ℕ}
    (hdiv : 3^e ∣ Nat.card (blockSystem U B))
    (hN : quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype ≠ ⊥) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual
      (Nat.card (blockSystem U B) / 3^e) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let f := L.subtype
  let N := quartetCubicCore ρ f
  let P := Classical.choice (inferInstance : Nonempty (Sylow 3 R))
  let S : Subgroup R := P
  have hNp : IsPGroup 3 N := quartet_cubic_core_isPGroup ρ f
    (quartetPairingWreath_injective U hB hsize) Subtype.val_injective
  have hNS : N ≤ S := by
    have h := P.is_maximal' (P.isPGroup'.to_sup_of_normal_right hNp) le_sup_left
    exact sup_eq_left.mp h
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
  let : IsPretransitive R (blockSystem U B) := ⟨quartetPairingWreath_top_transitive U hB hsize⟩
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp f
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let A : Representation (ZMod 2) R (blockSystem U B → D) := wreathCoordinateRepresentation ρ ℓ.dual
  have hvector : ∀ i : blockSystem U B, ∃ v : D, ∀ z : D, z ≠ 0 → ∃ a : S,
      (ρ a.val).right • i = i ∧ ℓ.dual ((ρ a.val).left i) v = z := by
    intro i
    obtain ⟨v,_,hv⟩ := quartetPairingWreath_cubic_dual_orbit U hB hsize i hN
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨g,hg⟩ := hv z hz
    refine ⟨⟨g.val,hNS g.property⟩,?_,?_⟩
    · change (ρ g.val).right • i = i
      rw [quartet_cubic_core_top ρ f g, one_smul]
    · change ℓ.dual (quartetCubicCoordinate ρ f i g) v = z
      rw [Representation.dual_apply] at hg ⊢
      change (Module.Dual.transpose (quartetPairingRepresentation
        (f ((quartetCubicCoordinate ρ f i g)⁻¹)))) v = z
      rw [map_inv]
      exact hg
  have hcount := card_orbitRel_quotient_le_div_of_sylow P hdiv
  have hgen : GeneratedByAtMost (A.comp S.subtype) (Nat.card (blockSystem U B) / 3^e) :=
    wreath_coordinate_generatedBy_orbits (ρ.comp S.subtype) ℓ.dual hvector hcount
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 2) := ⟨by
    change (Nat.card P : ZMod 2) ≠ 0
    rw [ha, Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((3:ℕ) : ZMod 2) ≠ 0)⟩
  have hu := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) S.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (A.comp S.subtype) hgen)
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining hu
    (quartetTranslationDualProjection U hB hsize)
    (quartetTranslationDualProjection_surjective U hB hsize)

/-- A three-block quartet has a one-generator bound on every invariant
subspace of its actual translation dual. -/
theorem three_quartet_translation_dual_uniform (hs : Nat.card (blockSystem U B) = 3) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual 1 := by
  have h := quartet_translation_dual_uniform_of_cubic_core U hB hsize (e := 1)
    (by rw [hs, pow_one]) (quartetPairingWreath_cubic_core_ne_bot_of_three U hB hsize hs)
  simpa only [hs, pow_one, Nat.reduceDiv] using h

/-- info: 'Erdos1162.quartet_translation_dual_uniform_of_cubic_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_translation_dual_uniform_of_cubic_core

/-- info: 'Erdos1162.three_quartet_translation_dual_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_quartet_translation_dual_uniform

end Erdos1162
