module

public import Erdos1162.MinimalDerivedHead
public import Erdos1162.NaturalFourQuotientCount
public import Erdos1162.QuartetTranslationDual
import all Erdos1162.NineAffineQuotientComparison
import Mathlib.Tactic.NormNum

/-!
# Additive comparison for two quartets with a full Klein layer

For a transitive `U ≤ S_8` with two minimal blocks of four points, `U` modulo its translation kernel
acts faithfully on the six pairing labels (`two_quartet_pairing_has_faithful_six_label_action`), and
`U` is solvable (`two_quartet_action_solvable`). When the translation kernel is the full product of
the two Klein planes, is minimal normal and contains its centralizer,
`two_quartet_independent_quotient_maps_le` gives
`|OrbitQuotientMap J U| ≤ |Aut(U)| 2^⌊b/2⌋ + |OrbitQuotientMap J V|` with `V ≤ S_6` for every
`J ≤ S_b`: the full epimorphisms cost one exterior binary character.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
    {x : Fin 8} {B : Set (Fin 8)} (hB : IsMinimalBlock U x B)

/-- Conjugation on the two actual planes is recorded by the pairing
action on the six original pairing labels. -/
theorem two_quartet_pairing_has_faithful_six_label_action
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2) :
    ∃ f : (U ⧸ quartetTranslationKernel U hB hsize) →* Perm (Fin 6), Function.Injective f := by
  let D := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let T := inducedGroup U (blockSystem U B)
  let ρ := quartetPairingWreath U hB hsize
  have hn : Nat.card (Fin 3 × (blockSystem U B)) = 6 := by
    rw [Nat.card_prod,Nat.card_fin,hblocks]
  let e := Finite.equivFinOfCardEq hn
  let f := WreathProduct.toPerm D T (blockSystem U B) (Fin 3)
  exact ⟨e.permCongrHom.toMonoidHom.comp (f.comp ρ),e.permCongrHom.injective.comp
    (WreathProduct.toPerm_injective.comp (quartetPairingWreath_injective U hB hsize))⟩

include hB in
/-- An action on two quartet blocks is solvable. The block stabilizer acts
through the product of the two actual solvable quartet components. -/
theorem two_quartet_action_solvable
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2) :
    Group.IsSolvable U := by
  let D := (inducedGroup (stabilizer U B) B)
  let T := inducedGroup U (blockSystem U B)
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let τ := wreathTopHom ρ
  have hρ := hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
  let e := Finite.equivFinOfCardEq hblocks
  let q := Finite.equivFinOfCardEq hsize
  let : Group.IsSolvable (Perm (Fin 4)) := symmetric_four_solvable
  let : Group.IsSolvable D :=
    Group.isSolvable_of_isSolvable_injective
      (f := q.permCongrHom.toMonoidHom.comp D.subtype)
      (q.permCongrHom.injective.comp D.subtype_injective)
  have h2 : Nat.card (Perm (Fin 2)) = 2 := by rw [Nat.card_perm,Nat.card_fin]; decide
  let : IsCyclic (Perm (Fin 2)) := isCyclic_of_prime_card h2
  let : IsMulCommutative (Perm (Fin 2)) := (inferInstance : IsCyclic (Perm (Fin 2))).isMulCommutative
  let : Group.IsSolvable T :=
    Group.isSolvable_of_isSolvable_injective
      (f := e.permCongrHom.toMonoidHom.comp T.subtype)
      (e.permCongrHom.injective.comp T.subtype_injective)
  let g : τ.ker →* D × D := {
    toFun a := ((ρ a.val).left (e.symm 0),(ρ a.val).left (e.symm 1))
    map_one' := by
      change ((ρ (1 : U)).left (e.symm 0),(ρ (1 : U)).left (e.symm 1)) = 1
      simp only [ρ.map_one,one_left_apply]
      rfl
    map_mul' a b := by
      have h : (ρ a.val).right = 1 := a.property
      change ((ρ (a.val*b.val)).left (e.symm 0),(ρ (a.val*b.val)).left (e.symm 1)) = _
      simp only [map_mul,mul_left_apply,h,inv_one,one_smul]
      rfl }
  have hg : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    apply hρ
    apply WreathProduct.ext
    · intro i
      obtain ⟨j,rfl⟩ := e.symm.surjective i
      fin_cases j
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    · exact (show (ρ a.val).right = 1 from a.property).trans b.property.symm
  let : Group.IsSolvable τ.ker := Group.isSolvable_of_isSolvable_injective (f := g) hg
  exact Group.isSolvable_of_ker_le_range τ.ker.subtype τ (by simp)

/-- When the full Klein translation kernel is minimal and self-centralizing,
the literal six-label pairing action counts all proper axes. The full
epimorphisms cost one exterior binary character. -/
theorem two_quartet_independent_quotient_maps_le
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)
    (hfull : Function.Surjective (quartetTranslationCoordinates U hB hsize))
    (hmin : ∀ N : Subgroup U, N.Normal → N ≤ quartetTranslationKernel U hB hsize →
      N = ⊥ ∨ N = quartetTranslationKernel U hB hsize)
    (hself : Subgroup.centralizer (quartetTranslationKernel U hB hsize : Set U) ≤
      quartetTranslationKernel U hB hsize) :
    ∃ V : Subgroup (Perm (Fin 6)), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        Nat.card (U ≃* U)*2^(b/2)+Nat.card (OrbitQuotientMap J V) := by
  let E := quartetTranslationKernel U hB hsize
  let τ := quartetTranslationCoordinates U hB hsize
  let P := Multiplicative (ZMod 2)
  let η : E →* P :=
    (Pi.evalMonoidHom (fun _ : Fin 2 => P) 0).comp
      ((Pi.evalMonoidHom (fun _ : (blockSystem U B) => Multiplicative QuartetBinaryPlane) (blockSystem.baseBlock U B)).comp τ)
  have hη : ∃ x : E, η x ≠ 1 := by
    let v : Multiplicative ((blockSystem U B) → QuartetBinaryPlane) := Multiplicative.ofAdd (fun _ _ => 1)
    obtain ⟨z,hz⟩ := hfull v
    refine ⟨z,?_⟩
    change (τ z).toAdd (blockSystem.baseBlock U B) 0 ≠ 0
    rw [hz]
    change (1:ZMod 2) ≠ 0
    decide
  have hne : E ≠ ⊥ := by
    obtain ⟨z,hz⟩ := hη
    intro h
    have he : z.val = 1 := Subgroup.mem_bot.mp (h ▸ z.property)
    exact hz (by rw [show z = 1 from Subtype.ext he,map_one])
  let : Group.IsSolvable U := two_quartet_action_solvable U hB hsize hblocks
  obtain ⟨f,hf⟩ := two_quartet_pairing_has_faithful_six_label_action U hB hsize hblocks
  refine ⟨f.range,fun b J => ?_⟩
  let q := QuotientGroup.mk' E
  have hker (N : Subgroup U) (hN : N.Normal) (hn : N ≠ ⊥) : q.ker ≤ N := by
    let := hN
    rw [QuotientGroup.ker_mk' E]
    exact minimal_self_centralizing_le_nontrivial_normal E hmin hself N hN hn
  have ht := card_orbitQuotientMap_le_of_ker_le J q
    (QuotientGroup.mk'_surjective E) hker
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf),add_comm] at ht
  exact ht.trans (Nat.add_le_add_right
    (solvable_minimal_self_centralizing_epimorphisms_le_prime_characters
      E hne hmin hself Nat.prime_two J η hη) _)

/-- info: 'Erdos1162.two_quartet_independent_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_independent_quotient_maps_le

end Erdos1162
