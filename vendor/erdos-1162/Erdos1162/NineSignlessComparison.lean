module

public import Erdos1162.TripleBlockTernaryChart
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.PrimeCharacterBound
import Erdos1162.ComparedOrbitDeletion

/-!
# Quotient map comparison for signless nine-point actions

For a transitive `U ≤ S₉` with a three-point minimal block whose signed quotient acts faithfully on
the three blocks, `nine_signless_quotient_maps_le` finds `V ≤ S₃` and `D` such that the quotient
maps from any `J ≤ S_b` to `U` number at most `D·3^(b/3)` times those to `V`. The factor `3^(b/3)`
pays one ternary exterior character.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

/-- A sign-compressed nine-point action with trivial block kernel pays one
ternary exterior character and retains its actual action on the three blocks. -/
theorem nine_signless_quotient_maps_le
    (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
    {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)
    (hsign : (wreathTopHom (tripleBlockSignWreath U hB hsize)).ker = ⊥) :
    ∃ V : Subgroup (Perm (Fin 3)), ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hs : Nat.card (blockSystem U B) = 3 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  let ρ := tripleBlockWreath U hB hsize
  let L := (tripleBlockComponentMap U hsize).range
  let σ := Perm.sign.comp L.subtype
  let K := ((WreathProduct.map σ).comp ρ).ker
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let hL : 3 ∣ Nat.card L := tripleBlockComponent_three_dvd U hB hsize
  let e := quartetTernaryKernelEquiv L hL
  let hlocal := quartetTernaryKernelEquiv_conj L hL
  let hρ := tripleBlockWreath_injective U hB hsize
  let eK := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (elementaryWreathKernelEquiv ρ σ e quartetTernaryRepresentation hlocal hρ)
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    eK.injective ((map_mul eK a b).trans ((mul_comm _ _).trans (map_mul eK b a).symm))
  have hsep := elementary_wreath_separates_of_ambient_dual ρ σ e quartetTernaryRepresentation hlocal hρ
    (tripleBlock_ternary_ambient_dual_uniform U hB hsize hs)
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let T := inducedGroup U (blockSystem U B)
  let top : R →* T := wreathTopHom (tripleBlockSignWreath U hB hsize)
  let f := (Finite.equivFinOfCardEq hs).permCongrHom.toMonoidHom.comp (T.subtype.comp top)
  have hf : Function.Injective f := (Finite.equivFinOfCardEq hs).permCongrHom.injective.comp
    (T.subtype_injective.comp ((MonoidHom.ker_eq_bot_iff top).mp hsign))
  refine ⟨f.range,D,fun b J => ?_⟩
  have hcount : Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J R) := by
    simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J hsep
      (fun F => permutation_prime_character_card_le Nat.prime_three F.exteriorKernel)
  rwa [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount

/-- info: 'Erdos1162.nine_signless_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_signless_quotient_maps_le

end Erdos1162
