module

public import Erdos1162.QuartetTernaryChart
public import Erdos1162.ExteriorKernelCharacterBudget
import Erdos1162.ComparedOrbitDeletion

/-!
# Quartet character layers from dual generator bounds

Let `U` be transitive with a minimal four-point block having `s` translates. If every binary
translation-dual subrepresentation needs at most `r₂` generators, `quartet_binary_separates` gives
each invariant kernel quotient `r₂` characters whose conjugates separate points. Assuming also an
`r₃`-generator bound for every ternary dual subrepresentation,
`quartet_character_count_of_dual_bounds` bounds the quotient-map count from `J ≤ S_b` to `U` by
`D·M₂^r₂·M₃^r₃` times the count for some `V ≤ S_{2s}`, where `M₂,M₃` bound the binary and ternary
character counts of subgroups of index at most `|U|` in `J`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- A generator bound for the actual binary translation dual gives the same
number of separating exterior characters. -/
theorem quartet_binary_separates {r₂ : ℕ}
    (hbinary : SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual r₂) :
    OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) r₂ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let e₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let e := e₀.trans (quartetTranslationKernelEquiv U hB hsize)
  let S := quartetTranslationSubrepresentation U hB hsize
  let lift (g : R) := (QuotientGroup.mk'_surjective K g).choose
  apply separates_of_dual_generators 2 π e S.toRepresentation lift _ hbinary
  intro g k
  apply Subtype.ext
  funext i
  have h := quartet_original_kernel_coordinate_conj U hB hsize (lift g) i (e₀ k)
  have he : π (lift g) = g := (QuotientGroup.mk'_surjective K g).choose_spec
  change (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal (lift g) (e₀ k))).toAdd i =
    quartetPairingCoordinateRepresentation U hB hsize g (quartetTranslationCoordinates U hB hsize (e₀ k)).toAdd i
  calc
    _ = quartetPairingCoordinateRepresentation U hB hsize (π (lift g))
        (quartetTranslationCoordinates U hB hsize (e₀ k)).toAdd i := h
    _ = _ := by rw [he]

/-- Relabel the actual sign wreath without changing the underlying block action. -/
noncomputable def quartetSignPermutation {v : ℕ} (hlabels : 2 * Nat.card (blockSystem U B) = v) :
    ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin v) := by
  let e : ℤˣ × blockSystem U B ≃ Fin v := Finite.equivFinOfCardEq (by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,hlabels])
  exact e.permCongrHom.toMonoidHom.comp
    ((WreathProduct.toPerm ℤˣ (inducedGroup U (blockSystem U B)) (blockSystem U B) ℤˣ).comp
      (quartetSignWreath U hB hsize))

theorem quartetSignPermutation_injective {v : ℕ} (hlabels : 2 * Nat.card (blockSystem U B) = v) :
    Function.Injective (quartetSignPermutation U hB hsize hlabels) :=
  let e : ℤˣ × blockSystem U B ≃ Fin v := Finite.equivFinOfCardEq (by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,hlabels])
  e.permCongrHom.injective.comp
    (WreathProduct.toPerm_injective.comp (QuotientGroup.kerLift_injective _))

set_option maxHeartbeats 600000 in
/-- The original translation and ternary quotient fibres retain the genuine
sign quotient in any faithful permutation representation, with the stated
dual capacities. -/
theorem quartet_character_count_of_dual_bounds_of_embedding {v r₂ r₃ : ℕ}
    (hsize : Nat.card B = 4)
    (f : ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin v))
    (hf : Function.Injective f)
    (hbinary : SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual r₂)
    (hternary : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual r₃) :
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
  have h₂ := quartet_binary_separates U hB hsize hbinary
  have h₃ := elementary_wreath_separates_of_ambient_dual ρ σ (quartetTernaryKernelEquiv L hL)
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
    (quartetPairingWreath_injective U hB hsize) hternary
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

/-- The original translation and ternary quotient fibres retain the genuine
sign quotient on two labels per block, with the stated dual capacities. -/
theorem quartet_character_count_of_dual_bounds {v r₂ r₃ : ℕ}
    (hsize : Nat.card B = 4) (hlabels : 2 * Nat.card (blockSystem U B) = v)
    (hbinary : SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual r₂)
    (hternary : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual r₃) :
    ∃ V : Subgroup (Perm (Fin v)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V) := by
  exact quartet_character_count_of_dual_bounds_of_embedding U hB hsize
    (quartetSignPermutation U hB hsize hlabels) (quartetSignPermutation_injective U hB hsize hlabels)
    hbinary hternary

/-- info: 'Erdos1162.quartet_character_count_of_dual_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_character_count_of_dual_bounds

end Erdos1162
