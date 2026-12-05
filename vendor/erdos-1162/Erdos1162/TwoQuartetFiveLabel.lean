module

public import Erdos1162.TwoQuartetCubicCore
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases

/-!
# Five-label action of the common-cubic two-quartet quotient

For a transitive `U ≤ S_8` with two minimal blocks of four points, component order divisible by
three and the same cubic coordinate kernel on both blocks,
`two_quartet_common_cubic_quotient_has_faithful_five_label_action` shows that `U` modulo its
translation kernel acts faithfully on five labels: three cosets of a Sylow `2`-subgroup and the two
original blocks.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem perm_three_centralizer
    (q a : Perm (Fin 3)) (hne : q ≠ 1) (hq : q^3 = 1) (ha : a*q = q*a) :
    a = 1 ∨ a = q ∨ a = q*q := by
  exact (by decide : ∀ q a : Perm (Fin 3), q ≠ 1 → q^3 = 1 → a*q = q*a →
    a = 1 ∨ a = q ∨ a = q*q) q a hne hq ha

private theorem cubic_graph_coset_embedding {R : Type} [Group R] [Finite R]
    (χ : R →* Perm (Fin 2)) (p : χ.ker →* Perm (Fin 3)) (hp : Function.Injective p)
    (N : Subgroup R) [N.Normal] (hN : Nat.card N = 3) (hle : N ≤ χ.ker) :
    ∃ f : R →* Perm (Fin 5), Function.Injective f := by
  classical
  have hK : Nat.card χ.ker ∣ 6 := by
    have h := Subgroup.card_dvd_of_injective p hp
    rwa [Nat.card_perm,Nat.card_fin,show (3:ℕ).factorial = 6 by decide] at h
  have hχ : Nat.card (R ⧸ χ.ker) ∣ 2 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv]
    have h := χ.range.card_subgroup_dvd_card
    rwa [Nat.card_perm,Nat.card_fin,show (2:ℕ).factorial = 2 by decide] at h
  have hR : Nat.card R ∣ 12 := by
    rw [χ.ker.card_eq_card_quotient_mul_card_subgroup]
    exact Nat.mul_dvd_mul hχ hK
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 R := Classical.choice inferInstance
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hP : ¬ 3 ∣ Nat.card P := by
    rw [hk]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hR₃ : 3 ∣ Nat.card R := by rw [← hN]; exact N.card_subgroup_dvd_card
  have hindex₃ : 3 ∣ P.index := by
    rw [P.toSubgroup.card_eq_card_quotient_mul_card_subgroup] at hR₃
    exact (Nat.prime_three.dvd_mul.mp hR₃).resolve_right hP
  have hindex₁₂ : P.index ∣ 12 := P.toSubgroup.index_dvd_card.trans hR
  have hindex₂ := P.not_dvd_index
  have hindex : P.index = 3 := by
    have hmax := Nat.le_of_dvd (by decide : 0 < 12) hindex₁₂
    interval_cases h : P.index <;> norm_num [h] at *
  let X := R ⧸ P.toSubgroup
  let t := toPermHom R X
  let e : X ≃ Fin 3 := Finite.equivFinOfCardEq hindex
  have hNker (z : N) (hz : t z.val = 1) : z = 1 := by
    have hm : z.val ∈ P.toSubgroup := by
      rw [← stabilizer_quotient P.toSubgroup]
      exact Equiv.congr_fun hz ((1:R) : X)
    obtain ⟨m,hm'⟩ := P.isPGroup'.exists_orderOf_dvd_pow ⟨z.val,hm⟩
    have h₃ : orderOf z.val ∣ 3 := by
      rw [Subgroup.orderOf_coe,← hN]
      exact orderOf_dvd_natCard z
    have h₂ : orderOf z.val ∣ 2^m := by
      simpa only [Subgroup.orderOf_mk] using hm'
    have he : orderOf z.val = 1 := Nat.eq_one_of_dvd_coprimes
      ((by decide : Nat.Coprime 3 2).pow_right m) h₃ h₂
    exact Subtype.ext (orderOf_eq_one_iff.mp he)
  let t' := e.permCongrHom.toMonoidHom.comp t
  let d := (finSumFinEquiv (m := 3) (n := 2)).permCongrHom.toMonoidHom.comp
    (Perm.sumCongrHom (Fin 3) (Fin 2))
  have hd : Function.Injective d := (finSumFinEquiv (m := 3) (n := 2)).permCongrHom.injective.comp
    Perm.sumCongrHom_injective
  refine ⟨d.comp (t'.prod χ),hd.comp ((injective_iff_map_eq_one (t'.prod χ)).mpr ?_)⟩
  intro g hg
  have ht : t g = 1 := by
    apply e.permCongrHom.injective
    rw [map_one]
    exact congrArg (fun a : Perm (Fin 3) × Perm (Fin 2) => a.1) hg
  have hχg : g ∈ χ.ker :=
    congrArg (fun a : Perm (Fin 3) × Perm (Fin 2) => a.2) hg
  have hcentral (z : N) : MulAut.conjNormal g z = z := by
    let a : N := MulAut.conjNormal g z * z⁻¹
    have ha : t a.val = 1 := by
      change t (g*z.val*g⁻¹*z.val⁻¹) = _
      simp [map_mul,ht]
    have he := hNker a ha
    have h := congrArg (fun b : N => b*z) he
    simpa [a,mul_assoc] using h
  let : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [hN]; decide)
  obtain ⟨z,hz⟩ := exists_ne (1:N)
  let z' : χ.ker := Subgroup.inclusion hle z
  let g' : χ.ker := ⟨g,hχg⟩
  have hgz : g' * z' = z' * g' := by
    apply Subtype.ext
    change g*z.val = z.val*g
    have h := congrArg (fun a : N => a.val*g) (hcentral z)
    change g*z.val*g⁻¹*g = z.val*g at h
    simpa [mul_assoc] using h
  have hz' : p z' ≠ 1 := by
    intro h
    apply hz
    apply Subgroup.inclusion_injective hle
    apply hp
    simpa only [map_one] using h
  have hpow : (p z')^3 = 1 := by
    let j := p.comp (Subgroup.inclusion hle)
    have hz₃ : z^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by
      rw [← hN]
      exact orderOf_dvd_natCard z)
    change (j z)^3 = 1
    rw [← map_pow,hz₃,map_one]
  have hmem : g ∈ N := by
    have he := perm_three_centralizer (p z') (p g') hz' hpow (by
      simpa only [map_mul] using congrArg p hgz)
    rcases he with he | he | he
    · rw [← p.map_one] at he
      rw [show g = 1 from congrArg Subtype.val (hp he)]
      exact N.one_mem
    · rw [show g = z.val from congrArg Subtype.val (hp he)]
      exact z.property
    · rw [← map_mul] at he
      rw [show g = z.val*z.val from congrArg Subtype.val (hp he)]
      exact N.mul_mem z.property z.property
  exact congrArg Subtype.val (hNker ⟨g,hmem⟩ ht)

variable (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
    {x : Fin 8} {B : Set (Fin 8)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 4)

/-- The actual paired quotient of a common-cubic two-quartet action has
three Sylow-two coset labels and its two original block labels. -/
theorem two_quartet_common_cubic_quotient_has_faithful_five_label_action
    (hblocks : Nat.card (blockSystem U B) = 2)
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B))
    (hsame : let ρ := quartetPairingWreath U hB hsize
      let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
      ∀ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker) :
    ∃ f : (U ⧸ quartetTranslationKernel U hB hsize) →* Perm (Fin 5), Function.Injective f := by
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ : R →* WreathProduct (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
      (inducedGroup U (blockSystem U B)) (blockSystem U B) := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let e := Finite.equivFinOfCardEq hblocks
  let χ : R →* Perm (Fin 2) := e.permCongrHom.toMonoidHom.comp
    ((inducedGroup U (blockSystem U B)).subtype.comp (wreathTopHom ρ))
  have htop (r : R) (hr : r ∈ χ.ker) : (ρ r).right = 1 := by
    apply Subtype.ext
    apply e.permCongrHom.injective
    rw [Subgroup.coe_one,map_one]
    exact hr
  let p : χ.ker →* Perm (Fin 3) := {
    toFun r := f ((ρ r.val).left (blockSystem.baseBlock U B))
    map_one' := by simp only [Subgroup.coe_one,map_one,SemidirectProduct.one_left,Pi.one_apply]
    map_mul' r s := by
      change f ((ρ (r.val*s.val)).left (blockSystem.baseBlock U B)) = _
      rw [map_mul,mul_left_apply,htop r.val r.property]
      simp only [inv_one,one_smul,map_mul] }
  have hp : Function.Injective p := by
    apply (injective_iff_map_eq_one p).mpr
    intro r hr
    apply Subtype.ext
    exact two_quartet_common_cubic_pairing_graph U hB hsize hblocks hthree hsame
      (blockSystem.baseBlock U B) r.val (htop r.val r.property)
      (Subtype.val_injective (hr.trans (map_one f).symm))
  let N := quartetCubicCore ρ f
  have hN : Nat.card N = 3 := two_quartet_common_cubic_core_card_three U hB hsize hblocks hthree hsame
  have hle : N ≤ χ.ker := by
    intro r hr
    have hg := (mem_ker_map_comp.mp hr).1
    change e.permCongrHom ((ρ r).right.val) = 1
    rw [hg,Subgroup.coe_one,map_one]
  exact cubic_graph_coset_embedding χ p hp N hN hle

/-- info: 'Erdos1162.two_quartet_common_cubic_quotient_has_faithful_five_label_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_common_cubic_quotient_has_faithful_five_label_action

end Erdos1162
