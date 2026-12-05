module

public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.FourQuartetCommonTypeCapacity
public import Erdos1162.QuartetCharacterLayers
import Erdos1162.ComparedOrbitDeletion

/-!
# Cold comparison for two quartets with a common cubic kernel

For a transitive `U ≤ S_8` with two minimal blocks of four points whose cubic core has order three,
and with `U` modulo the translation kernel acting faithfully on five labels,
`two_quartet_common_type_cold_quotient_maps_le` gives
`|OrbitQuotientMap J U| ≤ D 2^((51/200) b) |OrbitQuotientMap J V|` with `V ≤ S_5` for every exterior
`J ≤ S_b` with no subgroup of index at most `|U|` having more than `2^((51/200) b)` binary
characters. The translation fibre costs one binary character.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- The actual common-cubic translation fibre costs one binary character.
A faithful five-label representation retains every quotient of its paired
action. -/
theorem two_quartet_common_type_cold_quotient_maps_le
    (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)] {x : Fin 8}
    {B : Set (Fin 8)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (hblocks : Nat.card (blockSystem U B) = 2)
    (hN : Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3)
    (f : (U ⧸ quartetTranslationKernel U hB hsize) →* Perm (Fin 5))
    (hf : Function.Injective f) :
    ∃ V : Subgroup (Perm (Fin 5)), ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      ¬ BinaryCharacterHotExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((51/200:ℝ)*b)*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (quartetTranslationKernelEquiv U hB hsize)
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    e.injective ((map_mul e a b).trans ((mul_comm _ _).trans (map_mul e b a).symm))
  have hbinary := quartet_common_type_translation_dual_uniform U hB hsize (m := 1)
    (by decide) hblocks hN
  have hseparates := quartet_binary_separates U hB hsize hbinary
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  refine ⟨f.range,D,fun b J hc => ?_⟩
  let t := (2:ℝ)^((51/200:ℝ)*b)
  have hcount : Nat.card (OrbitQuotientMap J U) ≤ D*⌊t⌋₊*Nat.card (OrbitQuotientMap J R) := by
    simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J hseparates (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        apply Nat.le_floor
        exact not_lt.mp fun hh => hc ⟨F.exteriorKernel,hle,hi.trans hR,hh⟩)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(⌊t⌋₊:ℝ)*Nat.card (OrbitQuotientMap J f.range) := by exact_mod_cast hcount
  apply hreal.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ t)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- info: 'Erdos1162.two_quartet_common_type_cold_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_common_type_cold_quotient_maps_le

end Erdos1162
