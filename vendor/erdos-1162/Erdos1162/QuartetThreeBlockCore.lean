module

public import Erdos1162.QuartetWreathChart
import Mathlib.GroupTheory.Sylow

/-!
# Cubic core of three-block quartet actions

For a transitive group with a minimal four-point block, `quartetPairingWreath_fullComponent` shows
that each block stabilizer in the pairing-compressed action realizes every local pairing permutation
on that block. When the block has three translates,
`quartetPairingWreath_cubic_core_ne_bot_of_three` shows that the cubic core of the compressed action
is nontrivial.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- The compressed quotient realizes each local pairing permutation over each
original block. -/
theorem quartetPairingWreath_fullComponent :
    WreathProduct.SurjectiveOnBlockStabilizers (quartetPairingWreath U hB hsize) := by
  have hfull := (hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding
    (Classical.arbitrary _)).map_comp
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict_surjective
  intro i d
  obtain ⟨⟨a,ha⟩,hd⟩ := hfull i d
  exact ⟨⟨QuotientGroup.mk' _ a,ha⟩,hd⟩

/-- Three original quartet blocks have a nontrivial cubic core. An order-three
lift from a block stabilizer fixes every block and has even pairing signs. -/
theorem quartetPairingWreath_cubic_core_ne_bot_of_three (hs : Nat.card (blockSystem U B) = 3) :
    quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype ≠ ⊥ := by
  intro hbot
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let η := quartetPairing (inducedGroup (stabilizer U B) B) hsize
  let Q := inducedGroup U (blockSystem U B)
  let R := U ⧸ ((WreathProduct.map η.rangeRestrict).comp
    (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _))).ker
  let ρ : R →* WreathProduct η.range Q (blockSystem U B) := quartetPairingWreath U hB hsize
  let top : R →* Q := {
    toFun a := (ρ a).right
    map_one' := by simp
    map_mul' a b := by simp }
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) top
  let H := stabilizer R (blockSystem.baseBlock U B)
  let F : H →* η.range := {
    toFun a := (ρ a.val).left (blockSystem.baseBlock U B)
    map_one' := by simp
    map_mul' a b := by
      have hfix : (ρ a.val).right • blockSystem.baseBlock U B = blockSystem.baseBlock U B :=
        a.property
      have hinv : (ρ a.val).right⁻¹ • blockSystem.baseBlock U B = blockSystem.baseBlock U B := by
        calc
          _ = (ρ a.val).right⁻¹ • ((ρ a.val).right • blockSystem.baseBlock U B) :=
            congrArg ((ρ a.val).right⁻¹ • ·) hfix.symm
          _ = blockSystem.baseBlock U B := inv_smul_smul _ _
      change (ρ (a.val*b.val)).left (blockSystem.baseBlock U B) = _
      simp only [map_mul, mul_left_apply, hinv] }
  have hf : Function.Surjective F := by
    intro y
    obtain ⟨⟨a,ha⟩,hy⟩ :=
      quartetPairingWreath_fullComponent U hB hsize (blockSystem.baseBlock U B) y
    exact ⟨⟨a,ha⟩,hy⟩
  have hH3 : 3 ∣ Nat.card H := by
    have he := QuotientGroup.quotientKerEquivOfSurjective F hf
    have hcard := F.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr he.toEquiv] at hcard
    rw [hcard]
    exact (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize).trans
      (dvd_mul_right _ _)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨n,hn⟩ := exists_prime_orderOf_dvd_card' 3 hH3
  have hn3 : n.val ^ 3 = 1 := by
    have h := pow_orderOf_eq_one n
    rw [hn] at h
    exact congrArg Subtype.val h
  let : IsPretransitive Q (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    exact ⟨(ρ a).right,ha⟩⟩
  let K := stabilizer Q (blockSystem.baseBlock U B)
  have hK : Nat.card K ≤ 2 := by
    have hQ := Nat.card_le_card_of_injective Q.subtype Q.subtype_injective
    rw [Nat.card_perm, hs, show (3 : ℕ).factorial = 6 by decide] at hQ
    have hc := K.card_mul_index
    have hi : K.index = 3 := (index_stabilizer_of_transitive Q (blockSystem.baseBlock U B)).trans hs
    rw [hi] at hc
    omega
  let g : K := ⟨(ρ n.val).right,n.property⟩
  have hg3 : g^3 = 1 := by
    apply Subtype.ext
    change (top n.val)^3 = 1
    rw [← map_pow, hn3, map_one]
  have hg : g = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hg3) with h | h
    · exact orderOf_eq_one_iff.mp h
    · have hd := orderOf_dvd_natCard g
      rw [h] at hd
      have hpos : 0 < Nat.card K := Nat.card_pos
      have hle := Nat.le_of_dvd hpos hd
      omega
  have htop : (ρ n.val).right = 1 := congrArg Subtype.val hg
  let σ := Equiv.Perm.sign.comp η.range.subtype
  have hmem : n.val ∈ quartetCubicCore ρ η.range.subtype := by
    apply mem_ker_map_comp.mpr
    refine ⟨htop,fun i => ?_⟩
    have hpow : (ρ n.val)^3 = 1 := by rw [← map_pow, hn3, map_one]
    rw [pow_succ, pow_two] at hpow
    have hlin : ((ρ n.val).left i)^3 = 1 := by
      rw [pow_succ, pow_two]
      simpa only [mul_left_apply, SemidirectProduct.mul_right, htop, one_mul, inv_one, one_smul,
        one_left_apply] using congrArg (fun v => v.left i) hpow
    have hsign : (σ ((ρ n.val).left i))^3 = 1 := by rw [← map_pow, hlin, map_one]
    rw [pow_succ, Int.units_sq, one_mul] at hsign
    exact hsign
  change quartetCubicCore ρ η.range.subtype = ⊥ at hbot
  rw [hbot] at hmem
  exact (orderOf_eq_prime_iff.mp hn).2 (Subtype.ext hmem)

/-- info: 'Erdos1162.quartetPairingWreath_cubic_core_ne_bot_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartetPairingWreath_cubic_core_ne_bot_of_three

end Erdos1162
