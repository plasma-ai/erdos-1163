module

public import Erdos1162.FourQuartetCharacterCases
import all Erdos1162.FourQuartetCommonTypeQuotient
import Mathlib.GroupTheory.Sylow

/-!
# Cubic core of a two-quartet action

For a transitive `U ≤ S_8` with two minimal blocks of four points and component order divisible by
three, the cubic core of the paired quotient is nontrivial (`two_quartet_cubic_core_ne_bot`). When
both blocks have the same cubic coordinate kernel, the core has order three
(`two_quartet_common_cubic_core_card_three`), and an element of the paired quotient that preserves
the blocks and acts trivially on the pairing labels of one quartet is trivial
(`two_quartet_common_cubic_pairing_graph`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem cube_one_perm_three_even :
    ∀ p : Perm (Fin 3), p^3 = 1 → Perm.sign p = 1 := by decide

variable (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
    {x : Fin 8} {B : Set (Fin 8)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)

include hblocks

/-- The actual paired quotient contains a nontrivial cubic kernel for
every nonbinary two-quartet chart. -/
theorem two_quartet_cubic_core_ne_bot (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B)) :
    quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype ≠ ⊥ := by
  let E := quartetTranslationKernel U hB hsize
  let R := U ⧸ E
  let T := inducedGroup U (blockSystem U B)
  let ρ : R →* WreathProduct (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range T
    (blockSystem U B) := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  have hU : 3 ∣ Nat.card U := hthree.trans
    ((Subgroup.card_dvd_of_surjective (f := toInducedGroup (stabilizer U B) B)
      toInducedGroup_surjective).trans
      (stabilizer U B).card_subgroup_dvd_card)
  have hE : IsPGroup 2 E := by
    intro k
    refine ⟨1,?_⟩
    rw [pow_one]
    apply quartetTranslationCoordinates_injective U hB hsize
    rw [map_pow,map_one]
    apply Multiplicative.toAdd.injective
    change 2 • ((quartetTranslationCoordinates U hB hsize) k).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2),show ((2:ℕ):ZMod 2) = 0 by decide,zero_smul]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp hE
  have hE' : ¬ 3 ∣ Nat.card E := by
    rw [hi]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hR : 3 ∣ Nat.card R := by
    rw [E.card_eq_card_quotient_mul_card_subgroup] at hU
    exact (Nat.prime_three.dvd_mul.mp hU).resolve_right hE'
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 hR
  have hz₃ : z^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hz)
  have hT : Nat.card T ∣ 2 := by
    have ht := T.card_subgroup_dvd_card
    rwa [Nat.card_perm,hblocks,show (2:ℕ).factorial = 2 by decide] at ht
  have htop : (ρ z).right = 1 := by
    let p := wreathTopHom ρ
    have hpo : orderOf (p z) ∣ 3 := (orderOf_map_dvd p z).trans (dvd_of_eq hz)
    have hpt : orderOf (p z) ∣ 2 := (orderOf_dvd_natCard (p z)).trans hT
    apply orderOf_eq_one_iff.mp
    have hd := Nat.dvd_gcd hpo hpt
    exact Nat.dvd_one.mp hd
  have hleft (i : blockSystem U B) : ((ρ z).left i)^3 = 1 := by
    have hz' : (ρ z)^3 = 1 := by rw [← map_pow,hz₃,map_one]
    have h := congrArg (fun g => g.left i) hz'
    simpa [pow_succ,mul_left_apply,SemidirectProduct.mul_right,htop,one_smul] using h
  have hmem : z ∈ quartetCubicCore ρ f := by
    apply mem_ker_map_comp.mpr
    refine ⟨htop,fun i => ?_⟩
    exact cube_one_perm_three_even (f ((ρ z).left i)) (by rw [← map_pow,hleft,map_one])
  intro he
  have hz' := Subgroup.mem_bot.mp (he ▸ hmem)
  rw [hz',orderOf_one] at hz
  contradiction

/-- A shared cubic coordinate kernel has a literal cubic core of order
three. All coordinates remain in their original chart. -/
theorem two_quartet_common_cubic_core_card_three
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B))
    (hsame : let ρ := quartetPairingWreath U hB hsize
      let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
      ∀ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker) :
    Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3 :=
  quartet_cubic_core_card_eq_three_of_same_kernels _ _ (quartetPairingWreath_injective U hB hsize)
    Subtype.val_injective (quartetPairingWreath_top_transitive U hB hsize)
    (two_quartet_cubic_core_ne_bot U hB hsize hblocks hthree) (blockSystem.baseBlock U B)
    (fun i => hsame i (blockSystem.baseBlock U B))

set_option maxHeartbeats 600000 in
/-- In the common-cubic case the block-preserving paired quotient has
faithful restriction to either quartet's three pairing labels. -/
theorem two_quartet_common_cubic_pairing_graph
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B))
    (hsame : let ρ := quartetPairingWreath U hB hsize
      let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
      ∀ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker)
    (i : blockSystem U B) :
    let ρ := quartetPairingWreath U hB hsize
    ∀ r, (ρ r).right = 1 → (ρ r).left i = 1 → r = 1 := by
  let ρ : U ⧸ quartetTranslationKernel U hB hsize →* WreathProduct
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
      (inducedGroup U (blockSystem U B)) (blockSystem U B) := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := quartetCubicCore ρ f
  let c (i : blockSystem U B) := quartetCubicCoordinate ρ f i
  have hsame' (k j : blockSystem U B) : (c k).ker = (c j).ker := hsame k j
  have hjoint := WreathProduct.pi_kernelCoordinate_injective (ρ := ρ)
    (quartetPairingWreath_injective U hB hsize) (Perm.sign.comp f)
  have hci (j : blockSystem U B) : Function.Injective (c j) := by
    apply (injective_iff_map_eq_one (c j)).mpr
    intro n hn
    apply hjoint
    funext k
    have hmem : n ∈ (c k).ker := (hsame' k j).symm ▸ (show n ∈ (c j).ker from hn)
    apply Subtype.ext
    exact (MonoidHom.mem_ker.mp hmem).trans (map_one (c k)).symm
  have hN : Nat.card N = 3 :=
    two_quartet_common_cubic_core_card_three U hB hsize hblocks hthree hsame
  let : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [hN]; decide)
  obtain ⟨n,hn⟩ := exists_ne (1:N)
  change ∀ r : U ⧸ quartetTranslationKernel U hB hsize,
    (ρ r).right = 1 → (ρ r).left i = 1 → r = 1
  intro r htop hi
  have hconj : MulAut.conjNormal r n = n := by
    apply hci i
    have h := quartetCubicCoordinate_conj ρ f r n i
    simpa [c,htop,hi] using h
  have hmem : r ∈ N := by
    apply mem_ker_map_comp.mpr
    refine ⟨htop,fun j => ?_⟩
    let p := f ((ρ r).left j)
    let q := f (c j n)
    have hq : q ≠ 1 := by
      intro h
      apply hn
      apply hci j
      rw [map_one]
      exact Subtype.val_injective (h.trans (map_one f).symm)
    have hqEven : Perm.sign q = 1 := by
      exact (mem_ker_map_comp.mp n.property).2 j
    have hcentral : c j n = (ρ r).left j * c j n * ((ρ r).left j)⁻¹ := by
      simpa only [htop,one_smul,hconj] using quartetCubicCoordinate_conj ρ f r n j
    have hcomm : (ρ r).left j * c j n = c j n * (ρ r).left j := by
      have h := congrArg (fun a => a * (ρ r).left j) hcentral
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using h.symm
    exact fin_three_sign_of_commuting_even p q
      ⟨hq,hqEven,by simpa only [map_mul] using congrArg f hcomm⟩
  have hn' : (⟨r,hmem⟩ : N) = 1 := by
    apply hci i
    exact hi.trans (map_one (c i)).symm
  exact congrArg Subtype.val hn'

/-- info: 'Erdos1162.two_quartet_common_cubic_pairing_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_common_cubic_pairing_graph

/-- info: 'Erdos1162.two_quartet_common_cubic_core_card_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_common_cubic_core_card_three

end Erdos1162
