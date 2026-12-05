module

public import Erdos1162.NineTripleTranslationKernel
public import Erdos1162.DiagonalSignedThreeBlock
import all Erdos1162.TripleBlockTernaryChart

/-!
# Five-label signed comparator for diagonal nine-point actions

For a transitive `U ≤ S₉` with a three-point minimal block and translation kernel `E`,
`nine_diagonal_signed_has_five_label_action` shows that in the diagonal case `U/E` acts faithfully
on two sign labels and the three block labels. In the same case,
`nine_diagonal_fourth_lifts_same_sign` shows that fourth powers of two elements with the same block
permutation agree in `U/E`. `nine_triple_top_fourth_cycle` finds an element of block order three
whose fourth power cycles the three blocks.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

local notation "ρ" => tripleBlockWreath U hB hsize
local notation "E" => nineTripleTranslationKernel U hB hsize
local notation "φ" => tripleBlockSignWreath U hB hsize

private noncomputable def intUnitsSignEquiv : ℤˣ ≃* Multiplicative (ZMod 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_units_int]
  let : IsCyclic ℤˣ := isCyclic_of_prime_card h
  let : IsCyclic (Multiplicative (ZMod 2)) := isCyclic_of_prime_card (by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
  apply mulEquivOfCyclicCardEq
  rw [h,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

private noncomputable abbrev nineBinarySignedWreath :=
  (WreathProduct.map intUnitsSignEquiv.toMonoidHom).comp φ

private theorem nine_binary_signed_wreath_injective : Function.Injective (nineBinarySignedWreath U hB hsize) := by
  intro a b h
  apply QuotientGroup.kerLift_injective
    ((WreathProduct.map (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype)).comp ρ)
  apply SemidirectProduct.ext
  · funext i
    exact intUnitsSignEquiv.injective (congrArg (fun z => z.left i) h)
  · exact congrArg (fun z => z.right) h

include hB in
private theorem nine_diagonal_block_count (hsize : Nat.card B = 3) : Nat.card (blockSystem U B) = 3 := by
  have h := hB.card_mul_card_blockSystem
  rw [hsize,Nat.card_fin] at h
  omega

/-- The literal diagonal sign quotient acts faithfully on two sign labels
and the original three block labels. -/
theorem nine_diagonal_signed_has_five_label_action
    (hdiag : ∀ a : U ⧸ E, (φ a).right = 1 → ∀ i j : blockSystem U B, (φ a).left i = (φ a).left j) :
    ∃ f : U ⧸ E →* Perm (Fin 5), Function.Injective f := by
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let ψ := nineBinarySignedWreath U hB hsize
  have hs : Fintype.card (blockSystem U B) = 3 := (Nat.card_eq_fintype_card (α := blockSystem U B)).symm.trans
    (nine_diagonal_block_count U hB hsize)
  have hd (a : U ⧸ E) (ha : (ψ a).right = 1) (i j : blockSystem U B) : (ψ a).left i = (ψ a).left j :=
    congrArg intUnitsSignEquiv (hdiag a ha i j)
  obtain ⟨f,hf⟩ := diagonal_signed_range_has_five_label_action ψ hs hd
  refine ⟨f.comp ψ.rangeRestrict,hf.comp ?_⟩
  exact fun _ _ h => nine_binary_signed_wreath_injective U hB hsize (congrArg Subtype.val h)

/-- Fourth powers of two literal lifts of one block top have the same
signed action, since their common top survives and their total signs vanish. -/
theorem nine_diagonal_fourth_lifts_same_sign
    (hdiag : ∀ a : U ⧸ E, (φ a).right = 1 → ∀ i j : blockSystem U B, (φ a).left i = (φ a).left j)
    {a b : U} (h : (ρ a).right = (ρ b).right) :
    QuotientGroup.mk' E (a^4) = QuotientGroup.mk' E (b^4) := by
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let ψ := nineBinarySignedWreath U hB hsize
  let π := QuotientGroup.mk' E
  let m := signedWreathTotalSign.comp ψ
  have hs : Fintype.card (blockSystem U B) = 3 := (Nat.card_eq_fintype_card (α := blockSystem U B)).symm.trans
    (nine_diagonal_block_count U hB hsize)
  have hd (r : U ⧸ E) (hr : (ψ r).right = 1) (i j : blockSystem U B) : (ψ r).left i = (ψ r).left j :=
    congrArg intUnitsSignEquiv (hdiag r hr i j)
  have hi : Function.Injective m := by
    intro x y he
    have he' : (signedWreathTotalSign.comp ψ.range.subtype) (ψ.rangeRestrict x) =
        (signedWreathTotalSign.comp ψ.range.subtype) (ψ.rangeRestrict y) := he
    exact nine_binary_signed_wreath_injective U hB hsize (congrArg Subtype.val
      (diagonal_signed_range_injective ψ hs hd he'))
  apply hi
  change m (π (a^4)) = m (π (b^4))
  rw [map_pow,map_pow,map_pow,map_pow]
  apply Prod.ext
  · exact ((by decide : ∀ s : Multiplicative (ZMod 2), s^4 = 1) (m (π a)).1).trans
      (((by decide : ∀ s : Multiplicative (ZMod 2), s^4 = 1) (m (π b)).1).symm)
  · exact congrArg (fun t => t^4) h

/-- An original block cycle occurs in the fourth power of an original
group element. This element can be used as a chosen even-signed lift. -/
theorem nine_triple_top_fourth_cycle :
    ∃ a : U, orderOf ((ρ a).right) = 3 ∧
      ∀ i : blockSystem U B, ∃ n : ℕ, ((ρ (a^4)).right)^n • blockSystem.baseBlock U B = i := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T := inducedGroup U (blockSystem U B)
  have hs := nine_diagonal_block_count U hB hsize
  have hdiv := (stabilizer T (blockSystem.baseBlock U B)).index_dvd_card
  rw [index_stabilizer_of_transitive,hs] at hdiv
  obtain ⟨q,hq⟩ := exists_prime_orderOf_dvd_card' 3 hdiv
  obtain ⟨a,ha⟩ := toInducedGroup_surjective q
  have hq' : (ρ a).right = q := ha
  have hq3 := (orderOf_eq_prime_iff.mp hq).1
  have hqne := (orderOf_eq_prime_iff.mp hq).2
  have hq4 : q^4 = q := by rw [show (4:ℕ) = 3+1 by decide,pow_succ,hq3,one_mul]
  let z : blockSystem U B ≃ Fin 3 := Finite.equivFinOfCardEq hs
  let t := Equiv.swap (z (blockSystem.baseBlock U B)) 0
  let e := z.trans t
  have he : e (blockSystem.baseBlock U B) = 0 := by simp [e,t]
  let f := e.permCongrHom.toMonoidHom.comp T.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  have hp3 : (f q)^3 = 1 := by rw [← map_pow,hq3,map_one]
  have hpne : f q ≠ 1 := fun h => hqne (hf (h.trans (map_one _).symm))
  have htop : (ρ (a^4)).right = q := calc
    _ = (ρ a).right^4 := map_pow (wreathTopHom ρ) a 4
    _ = q := by rw [hq',hq4]
  refine ⟨a,hq'.symm ▸ hq,fun i => ?_⟩
  obtain ⟨n,hn⟩ := order_three_cycle_on_three (f q) hp3 hpne (e i)
  have hbase : e.symm 0 = blockSystem.baseBlock U B := by apply e.injective; rw [e.apply_symm_apply,he]
  refine ⟨n.val,e.injective ?_⟩
  rw [← map_pow] at hn
  change e ((q.val^n.val) (e.symm 0)) = e i at hn
  change e (((ρ (a^4)).right^n.val).val (blockSystem.baseBlock U B)) = e i
  have hqpow : (q^n.val).val = q.val^n.val := map_pow T.subtype q n.val
  rw [htop,hqpow,← hbase]
  exact hn

/-- info: 'Erdos1162.nine_diagonal_fourth_lifts_same_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_diagonal_fourth_lifts_same_sign

end Erdos1162
