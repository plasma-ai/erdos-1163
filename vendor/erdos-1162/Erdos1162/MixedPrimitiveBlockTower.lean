module

public import Erdos1162.PrimitiveOrderDichotomy
public import Erdos1162.ImprimitiveEmbedding
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Minimal block towers ending in primitive budget actions

Defines the top action `IsMinimalBlock.Top` on translates of a minimal block, the condition
`SatisfiesOrderBudget` on its primitive component, one block layer `MixedBlockTop`, and the tower
family `DeepMixedBlockTower`. Under `UniformPrimitiveOrderBudget q`,
`deep_mixed_block_of_uniform_primitive` places every transitive action in a finite tower ending in
`PrimitiveBudgetTerminal q` (actions of order at most `2^(q w)` or, for `w ≥ 5`, containing the
natural alternating group), and `mixed_block_top_of_uniform_primitive` gives the first layer of an
imprimitive action.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- A primitive action which satisfies the order bound or contains the
natural alternating group on the same labels. -/
def PrimitiveBudgetTerminal (q : ℕ → ℕ) (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  Nat.card U ≤ 2^(q w) ∨ (5 ≤ w ∧ alternatingGroup (Fin w) ≤ U)

namespace IsMinimalBlock

variable {A X : Type} [Group A] [MulAction A X] {x : X} {B : Set X}

/-- The permutation group induced on the translates of the minimal block. -/
abbrev Top (_hB : IsMinimalBlock A x B) : Subgroup (Perm (blockSystem A B)) :=
  inducedGroup A (blockSystem A B)

theorem top_pretransitive (hB : IsMinimalBlock A x B) :
    IsPretransitive hB.Top (blockSystem A B) :=
  inferInstance

/-- Number the translates of the minimal block by the cosets of its stabilizer. -/
noncomputable def topNumbering (_hB : IsMinimalBlock A x B) [Finite A] :
    blockSystem A B ≃ Fin (Nat.card (blockSystem A B)) :=
  let e := orbitEquivQuotientStabilizer A B
  e.trans ((Finite.equivFin (A ⧸ stabilizer A B)).trans (finCongr (Nat.card_congr e).symm))

/-- The two permitted primitive components of a minimal block. -/
def SatisfiesOrderBudget (_hB : IsMinimalBlock A x B) (q : ℕ → ℕ) [Finite B] : Prop :=
  PrimitiveBudgetTerminal q (Nat.card B)
    (numberedGroup (inducedGroup (stabilizer A B) B) (Finite.equivFin B))

end IsMinimalBlock

/-- One actual minimal block with a permitted primitive component and a
quotient action in the specified family. -/
def MixedBlockTop (q : ℕ → ℕ) (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U x B),
      hB.SatisfiesOrderBudget q ∧
      P (Nat.card (blockSystem U B)) (numberedGroup hB.Top hB.topNumbering)

/-- Follow exactly the specified number of genuine minimal block layers. -/
def mixedBlockTowerAtDepth (q : ℕ → ℕ) (Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) :
    ℕ → (w : ℕ) → Subgroup (Perm (Fin w)) → Prop
  | 0 => Base
  | k+1 => MixedBlockTop q (mixedBlockTowerAtDepth q Base k)

/-- A tower of original minimal block systems, with the order dichotomy
at each layer. The quotient action always retains its literal labels. -/
def DeepMixedBlockTower (q : ℕ → ℕ) (Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ k : ℕ, mixedBlockTowerAtDepth q Base k w U

theorem deep_mixed_block_tower_iff {q : ℕ → ℕ}
    {Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    {w : ℕ} {U : Subgroup (Perm (Fin w))} :
    DeepMixedBlockTower q Base w U ↔ Base w U ∨ MixedBlockTop q (DeepMixedBlockTower q Base) w U := by
  constructor
  · rintro ⟨_ | k,h⟩
    · exact Or.inl h
    · obtain ⟨ht,x,B,hB,hD,hQ⟩ := h
      exact Or.inr ⟨ht,x,B,hB,hD,⟨k,hQ⟩⟩
  · rintro (h | ⟨ht,x,B,hB,hD,k,hQ⟩)
    · exact ⟨0,h⟩
    · exact ⟨k+1,ht,x,B,hB,hD,hQ⟩

private theorem primitive_budget_terminal_of_uniform {q : ℕ → ℕ}
    (h : UniformPrimitiveOrderBudget q) {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (hU : IsPreprimitive U (Fin w)) (hw : 2 ≤ w) : PrimitiveBudgetTerminal q w U := by
  let : IsPreprimitive U (Fin w) := hU
  let e := Finite.equivFin (Fin w)
  rcases h U (Fin w) (by simpa only [Nat.card_fin] using hw) with ho | ⟨hw₅,ha⟩
  · exact Or.inl (by simpa only [Nat.card_fin] using ho)
  · refine Or.inr ⟨by simpa only [Nat.card_fin] using hw₅,?_⟩
    intro σ hσ
    let τ := e.altCongrHom ⟨σ,hσ⟩
    obtain ⟨u,hu⟩ := ha τ.property
    change e.permCongrHom u.val = e.permCongrHom σ at hu
    exact (e.permCongrHom.injective hu) ▸ u.property

private theorem mixed_block_top_of_uniform_step {q : ℕ → ℕ} (h : UniformPrimitiveOrderBudget q)
    {P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    {w : ℕ} (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w))
    (him : ¬ IsPreprimitive U (Fin w)) (hw : 2 ≤ w)
    (hP : ∀ s < w, ∀ Q : Subgroup (Perm (Fin s)), IsPretransitive Q (Fin s) → P s Q) :
    MixedBlockTop q P w U := by
  let : IsPretransitive U (Fin w) := ht
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr hw
  let x : Fin w := ⟨0,by omega⟩
  obtain ⟨B,hB⟩ := exists_isMinimalBlock him x
  have hlt : Nat.card (blockSystem U B) < w := by
    simpa only [Nat.card_fin] using hB.card_blockSystem_lt_card
  have hD : hB.SatisfiesOrderBudget q := by
    rcases original_minimal_block_order_dichotomy h hB with hs | ha
    · have hc := Nat.card_congr
        (numberedGroupEquiv (inducedGroup (stabilizer U B) B) (Finite.equivFin B)).toEquiv
      exact Or.inl (hc.symm.le.trans hs)
    · exact Or.inr ha
  exact ⟨ht,x,B,hB,hD,hP _ hlt _ (isPretransitive_numberedGroup_iff.mpr hB.top_pretransitive)⟩

/-- The uniform primitive order theorem covers each transitive action by
an actual finite tower terminating in a primitive budget action. -/
theorem deep_mixed_block_of_uniform_primitive {q : ℕ → ℕ} (h : UniformPrimitiveOrderBudget q)
    (w : ℕ) (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w)) :
    DeepMixedBlockTower q (PrimitiveBudgetTerminal q) w U := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    apply deep_mixed_block_tower_iff.mpr
    by_cases hw : 2 ≤ w
    · by_cases hp : IsPreprimitive U (Fin w)
      · exact Or.inl (primitive_budget_terminal_of_uniform h U hp hw)
      · exact Or.inr (mixed_block_top_of_uniform_step h U ht hp hw ih)
    · have horder : Nat.card U ≤ 1 := U.card_le_card_group.trans (by
        rw [Nat.card_perm,Nat.card_fin]
        have he : w = 0 ∨ w = 1 := by omega
        rcases he with rfl | rfl <;> decide)
      exact Or.inl (Or.inl (horder.trans (Nat.two_pow_pos (q w))))

/-- An imprimitive action has a genuine first block layer. Its quotients
continue in the same tower with the same uniform order budget. -/
theorem mixed_block_top_of_uniform_primitive {q : ℕ → ℕ} (h : UniformPrimitiveOrderBudget q)
    {w : ℕ} (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w))
    (him : ¬ IsPreprimitive U (Fin w)) :
    MixedBlockTop q (DeepMixedBlockTower q (PrimitiveBudgetTerminal q)) w U := by
  have hw : 2 ≤ w := by
    by_contra! hsmall
    have : Subsingleton (Fin w) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact him IsPreprimitive.of_subsingleton
  exact mixed_block_top_of_uniform_step h U ht him hw (fun s _ => deep_mixed_block_of_uniform_primitive h s)

end Erdos1162

/-- info: 'Erdos1162.mixed_block_top_of_uniform_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.mixed_block_top_of_uniform_primitive
