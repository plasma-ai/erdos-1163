module

public import Erdos1162.QuartetThreeBlockCore
public import Erdos1162.WreathCoordinateRepresentation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Fin

/-!
# Injectivity of the wreath top projection for a trivial cubic core

For an injective wreath map `ρ : A → W(D,Q,I)` with full local components, `D ≤ S₃` and `3 ∣ |D|`,
`wreath_top_injective_of_trivial_cubic_core` shows that a trivial cubic core makes the projection
from `A` to `Q` injective. With at least one block and finite `A`,
`three_dvd_order_of_full_cubic_component` gives `3 ∣ |A|` from local fullness and `3 ∣ |D|`. The
injectivity result specializes to the pairing-compressed quartet quotient in
`quartet_pairing_top_injective_of_trivial_cubic_core`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
private theorem ternary_commutator_square_detects_transposition :
    ∀ c a : Perm (Fin 3), c^3 = 1 → c ≠ 1 → a^2 = 1 →
      (c*a*c⁻¹*a⁻¹)^2 = 1 → a = 1 := by decide

/-- The actual top acts faithfully when the cubic core is trivial. Every
member of the top kernel squares to the identity, and its coordinate
commutator with a local cubic element does too. -/
theorem wreath_top_injective_of_trivial_cubic_core {A D Q I : Type}
    [Group A] [Group D] [Finite D] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (f : D →* Perm (Fin 3))
    (hρ : Function.Injective ρ) (hf : Function.Injective f)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (hD : 3 ∣ Nat.card D)
    (hN : quartetCubicCore ρ f = ⊥) : Function.Injective (wreathTopHom ρ) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsquare (a : A) (ha : (ρ a).right = 1) : a^2 = 1 := by
    have ht : (ρ (a^2)).right = 1 := by
      rw [map_pow,pow_two,SemidirectProduct.mul_right,ha,one_mul]
    have hl (i : I) : (ρ (a^2)).left i = ((ρ a).left i)^2 := by
      simp only [pow_two,map_mul,mul_left_apply,ha,inv_one,one_smul]
    have hm : a^2 ∈ quartetCubicCore ρ f := by
      apply mem_ker_map_comp.mpr
      refine ⟨ht,fun i => ?_⟩
      change Perm.sign (f ((ρ (a^2)).left i)) = 1
      rw [hl,map_pow,map_pow,Int.units_sq]
    rw [hN] at hm
    exact hm
  have hlocalSquare (a : A) (ha : (ρ a).right = 1) (i : I) : ((ρ a).left i)^2 = 1 := by
    have h := congrArg (fun x => (ρ x).left i) (hsquare a ha)
    simpa only [pow_two,map_mul,mul_left_apply,ha,inv_one,one_smul,map_one,one_left_apply] using h
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' 3 hD
  have hc₃ : (f c)^3 = 1 := by rw [← map_pow,(orderOf_eq_prime_iff.mp hc).1,map_one]
  have hcneq : f c ≠ 1 := fun h => (orderOf_eq_prime_iff.mp hc).2 (hf (h.trans (map_one f).symm))
  apply (injective_iff_map_eq_one (wreathTopHom ρ)).mpr
  intro a ha
  change (ρ a).right = 1 at ha
  apply hρ
  rw [map_one]
  apply SemidirectProduct.ext _ ha
  funext i
  obtain ⟨⟨g,hgi⟩,hgc : (ρ g).left i = c⟩ := hfull i c
  let h := g*a*g⁻¹
  have hh : (ρ h).right = 1 := by
    simp [h,SemidirectProduct.mul_right,SemidirectProduct.inv_right,ha]
  have hh' : (ρ h).left i = c*(ρ a).left i*c⁻¹ := by
    have he := conj_left_of_smul_eq (ρ g) ha (mem_blockStabilizer.mp hgi)
    simpa only [h,map_mul,map_inv,hgc] using he
  have hz : (ρ (h*a⁻¹)).right = 1 := by
    simp [map_mul,SemidirectProduct.mul_right,map_inv,SemidirectProduct.inv_right,ha,hh]
  have hz' : (ρ (h*a⁻¹)).left i = c*(ρ a).left i*c⁻¹*((ρ a).left i)⁻¹ := by
    simp only [map_mul,map_inv,mul_left_apply,inv_left_apply,hh,ha,inv_one,one_smul,hh']
  have hs : (f ((ρ a).left i))^2 = 1 := by rw [← map_pow,hlocalSquare a ha i,map_one]
  have hs' := congrArg f (hlocalSquare (h*a⁻¹) hz i)
  rw [hz',map_pow,map_mul,map_mul,map_mul,map_inv,map_inv,map_one] at hs'
  apply hf
  change f ((ρ a).left i) = f 1
  rw [map_one]
  exact ternary_commutator_square_detects_transposition (f c) (f ((ρ a).left i)) hc₃ hcneq hs hs'

/-- A full local cubic component forces a cubic divisor in the order of the
actual group, even if the cubic core itself vanishes. -/
theorem three_dvd_order_of_full_cubic_component {A D Q I : Type}
    [Group A] [Finite A] [Group D] [Finite D] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (i : I)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (hD : 3 ∣ Nat.card D) : 3 ∣ Nat.card A := by
  have hd : Nat.card D ∣ Nat.card (blockStabilizer ρ i) :=
    Subgroup.card_dvd_of_surjective (hfull i)
  exact hD.trans (hd.trans (blockStabilizer ρ i).card_subgroup_dvd_card)

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_pairing_top_injective_of_trivial_cubic_core
    (hN : quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype = ⊥) :
    Function.Injective (wreathTopHom (quartetPairingWreath U hB hsize)) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  exact wreath_top_injective_of_trivial_cubic_core _ _ (quartetPairingWreath_injective U hB hsize)
    Subtype.val_injective (quartetPairingWreath_fullComponent U hB hsize)
    (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize) hN

/-- info: 'Erdos1162.quartet_pairing_top_injective_of_trivial_cubic_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_pairing_top_injective_of_trivial_cubic_core

end Erdos1162
