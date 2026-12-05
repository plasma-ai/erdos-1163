module

public import Erdos1162.NineSignlessDeletion
public import Erdos1162.NineMixedDeletion
public import Erdos1162.NineTripleTranslationKernel
import all Erdos1162.NineSignlessDeletion
import all Erdos1162.NineMixedDeletion
import all Erdos1162.MixedTernarySigns

/-!
# Sign cases for imprimitive nine-point actions

Defines `NineDiagonalLocalAction` (a transitive `U ≤ S₉` with a three-point minimal block whose
signed block kernel is diagonal and nontrivial) and `HasNineDiagonalOrbit`.
`nine_imprimitive_sign_cases` shows that every imprimitive transitive action of degree nine has a
triple block system with trivial, mixed or nontrivial diagonal signs: `NineSignlessLocalAction`,
`NineMixedLocalAction` or `NineDiagonalLocalAction`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

open WreathProduct

/-- A transitive nine-point action with an original triple block whose
signed block kernel is nontrivial and diagonal. -/
def NineDiagonalLocalAction (U : Subgroup (Perm (Fin 9))) : Prop :=
  ∃ htrans : IsPretransitive U (Fin 9),
    letI := htrans
    ∃ (x : Fin 9) (B : Set (Fin 9)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3),
      let E := nineTripleTranslationKernel U hB hsize
      let φ := tripleBlockSignWreath U hB hsize
      (∀ r : U ⧸ E, (φ r).right = 1 → ∀ i j : blockSystem U B, (φ r).left i = (φ r).left j) ∧
        (∃ r : U ⧸ E, (φ r).right = 1 ∧ ∃ i : blockSystem U B, (φ r).left i ≠ 1)

/-- The subgroup induces a diagonal signed local action on a support of
size nine. -/
def HasNineDiagonalOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, NineDiagonalLocalAction U ∧ ∃ u, InducesLocalAction H u U

private theorem nine_imprimitive_fibre_three (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hprod : r*s = 9) : r = 3 := by
  have hle : r ≤ 9 := Nat.le_of_dvd (by decide) ⟨s,hprod.symm⟩
  interval_cases r <;> omega

/-- Every imprimitive transitive nine-point action has an original triple
block system with trivial, mixed, or nontrivial diagonal signs. -/
theorem nine_imprimitive_sign_cases
    (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)] (hU : ¬ IsPreprimitive U (Fin 9)) :
    NineSignlessLocalAction U ∨ NineMixedLocalAction U ∨ NineDiagonalLocalAction U := by
  classical
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hU (0 : Fin 9)
  have hprod := hB.card_mul_card_blockSystem
  rw [Nat.card_fin] at hprod
  have hsize := nine_imprimitive_fibre_three _ _ hB.two_le_card hB.two_le_card_blockSystem hprod
  let φ := tripleBlockSignWreath U hB hsize
  let t := wreathTopHom φ
  by_cases hsign : t.ker = ⊥
  · left
    unfold NineSignlessLocalAction
    exact ⟨inferInstance,0,B,hB,hsize,hsign⟩
  right
  by_cases hmix : HasMixedTernarySigns φ
  · left
    unfold NineMixedLocalAction
    exact ⟨inferInstance,0,B,hB,hsize,hmix⟩
  right
  refine ⟨inferInstance,0,B,hB,hsize,?_,?_⟩
  · intro g hg i j
    by_contra hne
    apply hmix
    unfold HasMixedTernarySigns
    exact ⟨g,hg,i,j,hne⟩
  · obtain ⟨g,hgne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hsign
    have htop : (φ g.val).right = 1 := g.property
    refine ⟨g.val,htop,?_⟩
    by_contra hn
    apply hgne
    apply Subtype.ext
    have hφ : Function.Injective φ := QuotientGroup.kerLift_injective _
    apply hφ
    change φ g.val = φ 1
    rw [map_one]
    apply SemidirectProduct.ext
    · funext i
      exact not_not.mp (fun h => hn ⟨i,h⟩)
    · exact htop

/-- info: 'Erdos1162.nine_imprimitive_sign_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_imprimitive_sign_cases

end Erdos1162
