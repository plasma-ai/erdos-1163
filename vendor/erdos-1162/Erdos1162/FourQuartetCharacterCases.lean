module

public import Erdos1162.FourQuartetTrivialCoreCapacity
public import Erdos1162.QuartetCharacterLayers
import Erdos1162.ComparedOrbitDeletion

/-!
# Character comparison for four quartets with trivial cubic core

For a wreath embedding with transitive top image and base group embedded in `S₃`,
`quartet_cubic_core_card_eq_three_of_same_kernels` shows that a nontrivial cubic core has order
three if all coordinate maps restricted to the core have the same kernel. For a transitive group
with four translates of a minimal four-point block and trivial cubic core,
`four_quartet_character_count_of_trivial_cubic_core` compares orbit quotient maps with a four-point
group at the cost of at most four binary exterior character factors.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

/-- With a single coordinate kernel, any coordinate is faithful on the
nontrivial cubic core. Its image has order three. -/
theorem quartet_cubic_core_card_eq_three_of_same_kernels {A D Q I : Type}
    [Group A] [Group D] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (f : D →* Perm (Fin 3))
    (hρ : Function.Injective ρ) (hf : Function.Injective f)
    (htrans : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hN : quartetCubicCore ρ f ≠ ⊥) (i₀ : I)
    (hsame : ∀ i : I, (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f i₀).ker) :
    Nat.card (quartetCubicCore ρ f) = 3 := by
  let c := quartetCubicCoordinate ρ f i₀
  have hc : Function.Injective c := by
    apply (injective_iff_map_eq_one c).mpr
    intro u hu
    apply WreathProduct.pi_kernelCoordinate_injective hρ (Perm.sign.comp f)
    funext i
    apply Subtype.ext
    change quartetCubicCoordinate ρ f i u = quartetCubicCoordinate ρ f i 1
    rw [map_one]
    have hm : u ∈ c.ker := hu
    exact show u ∈ (quartetCubicCoordinate ρ f i).ker from (hsame i).symm ▸ hm
  calc
    Nat.card (quartetCubicCore ρ f) = Nat.card c.range := Nat.card_congr (MonoidHom.ofInjective hc).toEquiv
    _ = 3 := quartet_cubic_coordinate_card ρ f hρ hf htrans hN i₀

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)

/-- A trivial cubic core allows direct comparison to the four-label top
using at most four binary exterior characters. -/
theorem four_quartet_character_count_of_trivial_cubic_core
    (hsize : Nat.card B = 4) (hs : Nat.card (blockSystem U B) = 4)
    (hN : quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype = ⊥) :
    ∃ V : Subgroup (Perm (Fin 4)), ∃ D : ℕ, ∀ (b M₂ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^4*Nat.card (OrbitQuotientMap J V) := by
  classical
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (quartetTranslationKernelEquiv U hB hsize)
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    e.injective ((map_mul e a b).trans ((mul_comm _ _).trans (map_mul e b a).symm))
  have hsep := quartet_binary_separates U hB hsize
    (four_quartet_translation_dual_uniform_of_trivial_cubic_core U hB hsize hs hN)
  let f := fourQuartetTopPermutation U hB hsize hs
  have hf : Function.Injective f := fourQuartetTopPermutation_injective U hB hsize hs hN
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  refine ⟨f.range,D,fun b M₂ J hc => ?_⟩
  have h := quotient_maps_le_of_exterior_character_bound π (QuotientGroup.mk'_surjective K) J hsep
    (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact hc _ hle (hi.trans hR))
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  exact h

/-- info: 'Erdos1162.four_quartet_character_count_of_trivial_cubic_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_quartet_character_count_of_trivial_cubic_core

end Erdos1162
