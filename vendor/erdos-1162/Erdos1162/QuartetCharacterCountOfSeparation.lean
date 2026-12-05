module

public import Erdos1162.QuartetCharacterLayers
import Erdos1162.ComparedOrbitDeletion

/-!
# Quartet quotient-map counts from separating characters

Let `U` be transitive with a minimal four-point block, and assume its sign quotient embeds in `S_v`.
Given binary character separation on each invariant translation-kernel quotient with `r₂`
characters, `quartet_character_count_of_two_separates` assumes analogous ternary separation with
`r₃` characters, while `quartet_character_count_of_translation_separates` assumes every ternary dual
subrepresentation needs at most `r₃` generators. Both bound the quotient-map count from `J ≤ S_b` to
`U` by `D·M₂^r₂·M₃^r₃` times that for some `V ≤ S_v`, where `M₂,M₃` bound the respective character
counts for subgroups of index at most `|U|` in `J`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

set_option maxHeartbeats 600000 in
/-- The original translation and ternary quotient fibres retain the genuine
sign quotient in any faithful permutation representation, using separating characters for the actual binary translation kernel. -/
theorem quartet_character_count_of_two_separates {v r₂ r₃ : ℕ}
    (hsize : Nat.card B = 4)
    (f : ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin v))
    (hf : Function.Injective f)
    (hbinary : OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) r₂)
    (hternary : OrbitFibre.SeparatesKernelQuotients
      (QuotientGroup.mk' ((WreathProduct.map
        (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
          (quartetPairingWreath U hB hsize)).ker) (Multiplicative (ZMod 3)) r₃) :
    ∃ V : Subgroup (Perm (Fin v)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let σ := Perm.sign.comp L.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let q : R →* T := QuotientGroup.mk' N
  let hL : 3 ∣ Nat.card L := quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
  let e₂ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (quartetTranslationKernelEquiv U hB hsize)
  let e₃ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).trans
    (elementaryWreathKernelEquiv ρ σ (quartetTernaryKernelEquiv L hL)
      quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
      (quartetPairingWreath_injective U hB hsize))
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    e₂.injective ((map_mul e₂ a b).trans ((mul_comm _ _).trans (map_mul e₂ b a).symm))
  let : IsMulCommutative q.ker := isMulCommutative_iff.mpr fun a b =>
    e₃.injective ((map_mul e₃ a b).trans ((mul_comm _ _).trans (map_mul e₃ b a).symm))
  have h₂ := hbinary
  have h₃ := hternary
  let D₂ := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let D₃ := Nat.card (OrbitFibre.InvariantKernelSubgroups q) * Nat.card q.ker ^ Group.rank T
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  have hT : Nat.card T ≤ Nat.card U :=
    (Nat.card_le_card_of_surjective q (QuotientGroup.mk'_surjective N)).trans hR
  refine ⟨f.range,D₂*D₃,fun b M₂ M₃ J hc => ?_⟩
  have hcount₂ : Nat.card (OrbitQuotientMap J U) ≤ D₂*M₂^r₂*Nat.card (OrbitQuotientMap J R) := by
    exact quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J h₂ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hR)).1)
  have hcount₃ : Nat.card (OrbitQuotientMap J R) ≤ D₃*M₃^r₃*Nat.card (OrbitQuotientMap J T) := by
    exact quotient_maps_le_of_exterior_character_bound q
      (QuotientGroup.mk'_surjective N) J h₃ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hT)).2)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount₃
  apply (hcount₂.trans (Nat.mul_le_mul_left _ hcount₃)).trans_eq
  ac_rfl

set_option maxHeartbeats 600000 in
/-- The original translation and ternary quotient fibres retain the genuine
sign quotient in any faithful permutation representation, using separating characters for the actual binary translation kernel. -/
theorem quartet_character_count_of_translation_separates {v r₂ r₃ : ℕ}
    (hsize : Nat.card B = 4)
    (f : ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin v))
    (hf : Function.Injective f)
    (hbinary : OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) r₂)
    (hternary : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual r₃) :
    ∃ V : Subgroup (Perm (Fin v)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let σ := Perm.sign.comp L.subtype
  have hL : 3 ∣ Nat.card L := quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := elementary_wreath_separates_of_ambient_dual (quartetPairingWreath U hB hsize) σ
    (quartetTernaryKernelEquiv L hL) quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
    (quartetPairingWreath_injective U hB hsize) hternary
  exact quartet_character_count_of_two_separates U hB hsize f hf hbinary h

/-- info: 'Erdos1162.quartet_character_count_of_two_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_character_count_of_two_separates

/-- info: 'Erdos1162.quartet_character_count_of_translation_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_character_count_of_translation_separates

end Erdos1162
