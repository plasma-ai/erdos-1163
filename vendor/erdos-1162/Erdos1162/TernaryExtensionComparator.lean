module

public import Erdos1162.ConjugationRepresentation
public import Erdos1162.MinimalNormalSubgroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finite.Perm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Embedding small extensions of a group of order three

Let `A` be a normal subgroup of order three in a finite group `G` with `G ⧸ A` of order at most four
and exponent dividing two, and when `|G ⧸ A| = 4` let some element of `G` fail to commute with `A`.
Then `G` embeds in `S_3 × C₂` (`ternary_extension_embeds_symmetricThree_times_two`), so it acts
faithfully on five labels (`ternary_extension_embeds_five`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative commutatorElement

namespace Erdos1162

/-- A normal group of order three with a binary elementary quotient of order at
most four embeds in the product of a three-point action and one binary factor.
When the quotient has order four, its conjugation action must be nontrivial. -/
theorem ternary_extension_embeds_symmetricThree_times_two {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hA : Nat.card A = 3)
    (hQ : Nat.card (G ⧸ A) ≤ 4) (hsq : ∀ q : G ⧸ A, q^2 = 1)
    (hconj : Nat.card (G ⧸ A) = 4 → ∃ (g : G) (a : A), g*a.val ≠ a.val*g) :
    ∃ f : G →* (Perm (Fin 3) × Multiplicative (ZMod 2)), Function.Injective f := by
  classical
  let Q := G ⧸ A
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hQgroup : IsPGroup 2 Q := isPGroup_iff_pow_pow_eq_one.mpr fun q =>
    ⟨1,by simpa only [pow_one] using hsq q⟩
  obtain ⟨d,hd⟩ := IsPGroup.iff_card.mp hQgroup
  have hd' : d ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (by simpa only [← hd] using hQ)
  have hQcases : Nat.card Q = 1 ∨ Nat.card Q = 2 ∨ Nat.card Q = 4 := by
    interval_cases d <;> simp_all
  have hG : Nat.card G = Nat.card Q * 3 := by
    rw [← hA]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup A
  let P : Sylow 2 G := Classical.choice inferInstance
  have hP : (P : Subgroup G).index = 3 := by
    rw [Subgroup.index_eq_card_div,P.card_eq_multiplicity,hG,hd,
      Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),add_zero,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos d)]
  let X := G ⧸ (P : Subgroup G)
  let e : X ≃ Fin 3 := Finite.equivFinOfCardEq (P.1.index_eq_card.symm.trans hP)
  let π : G →* Perm (Fin 3) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)
  have hKle : π.ker ≤ (P : Subgroup G) := by
    intro g hg
    have he : MulAction.toPermHom G X g = 1 := by
      apply e.permCongrHom.injective
      rw [map_one]
      change π g = 1
      exact MonoidHom.mem_ker.mp hg
    rw [← MulAction.stabilizer_quotient (P : Subgroup G)]
    exact MulAction.mem_stabilizer_iff.mpr
      (Equiv.congr_fun he ((1 : G) : X))
  have hAgroup : IsPGroup 3 A := IsPGroup.iff_card.mpr ⟨1,by simpa using hA⟩
  have hdis : Disjoint A (P : Subgroup G) :=
    IsPGroup.disjoint_of_coprime hAgroup P.isPGroup' (by decide)
  have hone {g : G} (ha : g ∈ A) (hg : g ∈ π.ker) : g = 1 :=
    Subgroup.disjoint_def.mp hdis ha (hKle hg)
  let πA := π.rangeRestrict.comp A.subtype
  have hπA : Function.Injective πA := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro a ha
    exact Subgroup.mem_bot.mpr (Subtype.ext
      (hone a.property (MonoidHom.mem_ker.mpr
        (congrArg Subtype.val (MonoidHom.mem_ker.mp ha)))))
  have hdiv : 3 ∣ Nat.card π.range := by
    simpa only [hA] using Subgroup.card_dvd_of_injective πA hπA
  have hlarge : 3 ≤ Nat.card π.range := Nat.le_of_dvd Nat.card_pos hdiv
  have hsize : Nat.card π.ker ≤ 2 := by
    have hmul := Subgroup.card_ker_mul_card_range π
    by_cases hfour : Nat.card Q = 4
    · have hcard : Nat.card π.range = 6 := by
        have hupper : Nat.card π.range ≤ 6 := π.range.card_le_card_group.trans
          (by rw [Nat.card_perm,Nat.card_fin]; decide)
        suffices hne : Nat.card π.range ≠ 3 by omega
        intro hthree
        let : IsCyclic π.range := isCyclic_of_prime_card hthree
        let : IsMulCommutative π.range := inferInstance
        obtain ⟨g,a,ha⟩ := hconj hfour
        have hcomm : ⁅g,a.val⁆ ∈ A := (Subgroup.commutator_le_right ⊤ A)
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) a.property)
        have hker : ⁅g,a.val⁆ ∈ π.ker := by
          rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
          exact congrArg Subtype.val (mul_comm' (π.rangeRestrict g) (π.rangeRestrict a.val))
        exact ha (commutatorElement_eq_one_iff_mul_comm.mp (hone hcomm hker))
      rw [hG,hfour,hcard] at hmul
      omega
    · have hG' : Nat.card G ≤ 6 := by rw [hG]; omega
      have hh := Nat.mul_le_mul_left (Nat.card π.ker) hlarge
      omega
  have hdet : ∃ χ : G →* Multiplicative (ZMod 2),
      Function.Injective (χ.comp π.ker.subtype) := by
    rcases subsingleton_or_nontrivial π.ker with hsub | hnontriv
    · exact ⟨1,fun _ _ _ => hsub.allEq _ _⟩
    let : Nontrivial π.ker := hnontriv
    obtain ⟨k,hk⟩ := exists_ne (1 : π.ker)
    let q := QuotientGroup.mk' A
    have hqk : q k.val ≠ 1 := fun h =>
      hk (Subtype.ext (hone ((QuotientGroup.eq_one_iff k.val).mp h) k.property))
    have hinv (z : Q) : z⁻¹ = z :=
      inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsq z)
    let : IsMulCommutative Q := ⟨⟨fun a b => by
      rw [← hinv (a*b),mul_inv_rev,hinv b,hinv a]⟩⟩
    let : Module (ZMod 2) (Additive Q) := zmodModule hsq
    have hk' : (Additive.ofMul (q k.val) : Additive Q) ≠ 0 :=
      fun h => hqk (Additive.ofMul.injective h)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hk'
    let χ : G →* Multiplicative (ZMod 2) := l.toAddMonoidHom.toMultiplicative.comp q
    let χK := χ.comp π.ker.subtype
    have hne : χK k ≠ 1 := by
      intro h
      exact hl (congrArg Multiplicative.toAdd h)
    have hrange : 1 < Nat.card χK.range := χK.range.one_lt_card_iff_ne_bot.mpr (by
      intro h
      exact hne (Subgroup.mem_bot.mp (h ▸ (show χK k ∈ χK.range from ⟨k,rfl⟩))))
    have hmul := Subgroup.card_ker_mul_card_range χK
    have hh := Nat.mul_le_mul_left (Nat.card χK.ker) (show 2 ≤ Nat.card χK.range from hrange)
    have hkpos : 0 < Nat.card χK.ker := Nat.card_pos
    have hkcard : Nat.card χK.ker = 1 := by omega
    exact ⟨χ,(MonoidHom.ker_eq_bot_iff χK).mp (χK.ker.eq_bot_of_card_eq hkcard)⟩
  obtain ⟨χ,hχ⟩ := hdet
  let f := π.prod χ
  refine ⟨f,(MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr ?_)⟩
  intro g hg
  have hπg : g ∈ π.ker := MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp hg))
  have hχg : χ g = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp hg)
  have hg' : (⟨g,hπg⟩ : π.ker) = 1 :=
    hχ (hχg.trans (map_one (χ.comp π.ker.subtype)).symm)
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hg')

/-- The three-point coset action and the binary action use five labels together. -/
theorem ternary_extension_embeds_five {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hA : Nat.card A = 3)
    (hQ : Nat.card (G ⧸ A) ≤ 4) (hsq : ∀ q : G ⧸ A, q^2 = 1)
    (hconj : Nat.card (G ⧸ A) = 4 → ∃ (g : G) (a : A), g*a.val ≠ a.val*g) :
    ∃ f : G →* Perm (Fin 5), Function.Injective f := by
  obtain ⟨f,hf⟩ := ternary_extension_embeds_symmetricThree_times_two A hA hQ hsq hconj
  let C := Multiplicative (ZMod 2)
  let e : C ≃ Fin 2 := Finite.equivFinOfCardEq
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2))
  let ρ := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom C C)
  have hρ : Function.Injective ρ := e.permCongrHom.injective.comp MulAction.toPerm_injective
  let θ := (MonoidHom.id (Perm (Fin 3))).prodMap ρ
  have hθ : Function.Injective θ := Function.Injective.prodMap Function.injective_id hρ
  let l : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  exact ⟨l.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom _ _).comp (θ.comp f)),
    l.permCongrHom.injective.comp (Perm.sumCongrHom_injective.comp (hθ.comp hf))⟩

/-- info: 'Erdos1162.ternary_extension_embeds_symmetricThree_times_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ternary_extension_embeds_symmetricThree_times_two

/-- info: 'Erdos1162.ternary_extension_embeds_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ternary_extension_embeds_five

end Erdos1162
