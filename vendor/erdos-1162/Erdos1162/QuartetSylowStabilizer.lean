module

public import Erdos1162.QuartetSylowCapacity

/-!
# Sylow stabilizers and the quartet translation dual

In a transitive action, if the orbit of a Sylow `p`-subgroup through a point has size dividing the
degree, its point stabilizer has index prime to `p` in the full point stabilizer. Let `U` be
transitive with a minimal four-point block having `s` translates and `3^e ∣ s`. If every block orbit
of a Sylow `3`-subgroup of the quotient of `U` by its translation kernel has size dividing `s`,
`quartet_translation_dual_uniform_of_sylow_orbit_dvd` bounds the generators of each translation-dual
subrepresentation by `s/3^e`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

/-- If a Sylow orbit size divides the transitive degree, the local Sylow
stabilizer has index prime to its prime in the full stabilizer. -/
theorem sylow_stabilizer_index_not_dvd_of_orbit_card_dvd_degree
    {G I : Type} [Group G] [Finite G] [Finite I] [MulAction G I] [IsPretransitive G I]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (i : I)
    (hdvd : Nat.card (orbit P i) ∣ Nat.card I) :
    ¬ p ∣ ((P : Subgroup G).subgroupOf (stabilizer G i)).index := by
  let H := stabilizer G i
  let S : Subgroup G := P
  have hi : (S.subgroupOf H).index * H.index = H.relIndex S * S.index := by
    change S.relIndex H * H.index = H.relIndex S * S.index
    rw [← Subgroup.index_inf, ← Subgroup.index_inf, inf_comm]
  have hs : H.relIndex S = Nat.card (orbit P i) := by
    dsimp only [H,Subgroup.relIndex]
    rw [stabilizer_subgroupOf,index_stabilizer,← Nat.card_coe_set_eq]
  let : Nonempty (orbit P i) := ⟨⟨i,mem_orbit_self i⟩⟩
  obtain ⟨k,hk⟩ := hdvd
  have hH : H.index = Nat.card I := index_stabilizer_of_transitive G i
  rw [hs,hH,hk,mul_left_comm] at hi
  have he : (S.subgroupOf H).index*k = S.index := Nat.eq_of_mul_eq_mul_left Nat.card_pos hi
  intro h
  exact P.not_dvd_index (he ▸ dvd_mul_of_dvd_left h k)

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- The actual correlated translation dual has one generator per Sylow orbit
when each such orbit has size dividing the transitive degree. -/
theorem quartet_translation_dual_uniform_of_sylow_orbit_dvd {e : ℕ}
    (hdiv : 3^e ∣ Nat.card (blockSystem U B))
    (P : Sylow 3 (U ⧸ quartetTranslationKernel U hB hsize))
    (hP :
      letI := MulAction.compHom (blockSystem U B) (wreathTopHom (quartetPairingWreath U hB hsize))
      ∀ i : blockSystem U B, Nat.card (orbit P i) ∣ Nat.card (blockSystem U B)) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual
      (Nat.card (blockSystem U B) / 3^e) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let S : Subgroup R := P
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
  let : IsPretransitive R (blockSystem U B) := ⟨quartetPairingWreath_top_transitive U hB hsize⟩
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp L.subtype
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let A : Representation (ZMod 2) R (blockSystem U B → D) := wreathCoordinateRepresentation ρ ℓ.dual
  have hvector : ∀ i : blockSystem U B, ∃ v : D, ∀ z : D, z ≠ 0 → ∃ a : S,
      (ρ a.val).right • i = i ∧ ℓ.dual ((ρ a.val).left i) v = z := by
    intro i
    let H := stabilizer R i
    let K := S.subgroupOf H
    let φ : H →* L := blockCoordinate ρ i
    have hφ : Function.Surjective φ := quartetPairingWreath_fullComponent U hB hsize i
    let E := K.map φ
    have hn : ¬ 3 ∣ K.index := sylow_stabilizer_index_not_dvd_of_orbit_card_dvd_degree P i (hP i)
    have hnE : ¬ 3 ∣ E.index := fun h => hn (h.trans (K.index_map_dvd hφ))
    have hL : 3 ∣ Nat.card L :=
      quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
    rw [← E.card_mul_index] at hL
    have hE : 3 ∣ Nat.card E := ((Nat.Prime.dvd_mul Nat.prime_three).mp hL).resolve_right hnE
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 3 hE
    let C := Subgroup.zpowers a
    have hc : Nat.card C = 3 := (Nat.card_zpowers a).trans ha
    let f := L.subtype.comp (E.subtype.comp C.subtype)
    have hf : Function.Injective (quartetPairingRepresentation.comp f) :=
      quartetPairingRepresentation_injective.comp
        (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    obtain ⟨v,_,hv⟩ := quartet_binary_dual_orbit_of_card_three _ hc hf
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨a,ha⟩ := hv z hz
    obtain ⟨g,hg,hg'⟩ := a.val.property
    refine ⟨⟨g.val,hg⟩,g.property,?_⟩
    change ℓ.dual (φ g) v = z
    rw [hg']
    exact ha
  have hcount := card_orbitRel_quotient_le_div_of_sylow P hdiv
  have hgen : GeneratedByAtMost (A.comp S.subtype) (Nat.card (blockSystem U B) / 3^e) :=
    wreath_coordinate_generatedBy_orbits (ρ.comp S.subtype) ℓ.dual hvector hcount
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 2) := ⟨by
    change (Nat.card P : ZMod 2) ≠ 0
    rw [ha,Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((3:ℕ) : ZMod 2) ≠ 0)⟩
  have h := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) S.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (A.comp S.subtype) hgen)
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h
    (quartetTranslationDualProjection U hB hsize)
    (quartetTranslationDualProjection_surjective U hB hsize)

/-- info: 'Erdos1162.quartet_translation_dual_uniform_of_sylow_orbit_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_translation_dual_uniform_of_sylow_orbit_dvd

end Erdos1162
