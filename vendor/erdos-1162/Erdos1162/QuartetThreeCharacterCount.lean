module

public import Erdos1162.QuartetSylowCapacity
public import Erdos1162.QuartetTernaryChart
public import Erdos1162.ExteriorKernelCharacterBudget
import Erdos1162.ComparedOrbitDeletion

/-!
# Character count for three-block quartet actions

Let `U` be transitive with a minimal four-point block having three translates. Then
`three_quartet_character_count` gives `V ≤ S₆` and a constant `D` such that for every `J ≤ S_b`, the
quotient-map count from `J` to `U` is at most `D·M₂·M₃` times the count for `V`, whenever `M₂` and
`M₃` bound the binary and ternary character counts of every subgroup of index at most `|U|` in `J`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

private theorem three_quartet_binary_separates (hs : Nat.card (blockSystem U B) = 3) :
    OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) 1 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let e₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let e := e₀.trans (quartetTranslationKernelEquiv U hB hsize)
  let S := quartetTranslationSubrepresentation U hB hsize
  let lift (g : R) := (QuotientGroup.mk'_surjective K g).choose
  apply separates_of_dual_generators 2 π e S.toRepresentation lift _
    (three_quartet_translation_dual_uniform U hB hsize hs)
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

set_option maxHeartbeats 600000 in
include hB in
/-- The first two actual quartet layers use one binary and one ternary
exterior character and retain a faithful six-label sign quotient. -/
theorem three_quartet_character_count (hsize : Nat.card B = 4) (hs : Nat.card (blockSystem U B) = 3) :
    ∃ V : Subgroup (Perm (Fin 6)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂*M₃*Nat.card (OrbitQuotientMap J V) := by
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
  have h₂ := three_quartet_binary_separates U hB hsize hs
  have h₃ := elementary_wreath_separates_of_ambient_dual ρ σ (quartetTernaryKernelEquiv L hL)
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
    (quartetPairingWreath_injective U hB hsize) (three_quartet_ternary_ambient_dual_uniform U hB hsize hs)
  let D₂ := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let D₃ := Nat.card (OrbitFibre.InvariantKernelSubgroups q) * Nat.card q.ker ^ Group.rank T
  let f : T →* Perm (Fin 6) := threeQuartetSignPermutation U hB hsize hs
  have hf : Function.Injective f := threeQuartetSignPermutation_injective U hB hsize hs
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  have hT : Nat.card T ≤ Nat.card U :=
    (Nat.card_le_card_of_surjective q (QuotientGroup.mk'_surjective N)).trans hR
  refine ⟨f.range,D₂*D₃,fun b M₂ M₃ J hc => ?_⟩
  have hcount₂ : Nat.card (OrbitQuotientMap J U) ≤ D₂*M₂*Nat.card (OrbitQuotientMap J R) := by
    simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J h₂ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hR)).1)
  have hcount₃ : Nat.card (OrbitQuotientMap J R) ≤ D₃*M₃*Nat.card (OrbitQuotientMap J T) := by
    simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound q
      (QuotientGroup.mk'_surjective N) J h₃ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hT)).2)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount₃
  apply (hcount₂.trans (Nat.mul_le_mul_left _ hcount₃)).trans_eq
  ac_rfl

/-- info: 'Erdos1162.three_quartet_character_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_quartet_character_count

end Erdos1162
