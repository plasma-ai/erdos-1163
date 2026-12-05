module

public import Erdos1162.NumberedGroup
public import Erdos1162.MinimalBlock
public import Erdos1162.LargePrimitiveDeletion
public import Erdos1162.PrimitiveOrderBudget
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Uniform order budget for primitive actions

`UniformPrimitiveOrderBudget q` says that every finite faithful primitive action on `m ≥ 2` points
has order at most `2^(q m)` or, with `m ≥ 5`, contains the alternating group on its labels. It
suffices to check labelled subgroups of `S_w` (`uniform_primitive_order_budget_of_labelled`). The
budget applies to the induced group on a minimal block (`original_minimal_block_order_dichotomy`),
and with `q` log-sublinear it gives `LargePrimitiveOrderDichotomy`
(`large_primitive_order_dichotomy_of_uniform`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- In every finite faithful primitive action, either the order satisfies
the degree budget or the labelled image contains the natural alternating group. -/
def UniformPrimitiveOrderBudget (q : ℕ → ℕ) : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    [MulAction.IsPreprimitive G X], 2 ≤ Nat.card X →
    Nat.card G ≤ 2^(q (Nat.card X)) ∨
      (5 ≤ Nat.card X ∧ alternatingGroup (Fin (Nat.card X)) ≤
        numberedGroup G (Finite.equivFin X))

/-- A proof for literal labelled permutation subgroups gives the same
bound for arbitrary faithful primitive actions. -/
theorem uniform_primitive_order_budget_of_labelled {q : ℕ → ℕ}
    (h : ∀ w (U : Subgroup (Perm (Fin w))), MulAction.IsPreprimitive U (Fin w) →
      2 ≤ w → Nat.card U ≤ 2^(q w) ∨ (5 ≤ w ∧ alternatingGroup (Fin w) ≤ U)) :
    UniformPrimitiveOrderBudget q := by
  intro G X _ _ _ _ _ hprim hw
  let e := Finite.equivFin X
  rcases h _ (numberedGroup G e)
      ((isPreprimitive_numberedGroup_iff (e := e)).mpr hprim) hw with ho | ha
  · exact Or.inl ((Nat.card_congr (numberedGroupEquiv G e).toEquiv).le.trans ho)
  · exact Or.inr ha

/-- The uniform budget applies to the actual induced primitive group on
the fibre of an original minimal block. -/
theorem original_minimal_block_order_dichotomy {q : ℕ → ℕ}
    (h : UniformPrimitiveOrderBudget q) {A X : Type} [Group A] [Finite A]
    [Finite X] [MulAction A X] [IsPretransitive A X] {x : X}
    {B : Set X} (hB : IsMinimalBlock A x B) :
    Nat.card (inducedGroup (stabilizer A B) B) ≤ 2^(q (Nat.card B)) ∨
      (5 ≤ Nat.card B ∧ alternatingGroup (Fin (Nat.card B)) ≤
        numberedGroup (inducedGroup (stabilizer A B) B) (Finite.equivFin B)) := by
  let : IsPreprimitive (inducedGroup (stabilizer A B) B) B := hB.isPreprimitive_inducedGroup
  exact h (inducedGroup (stabilizer A B) B) B hB.two_le_card

/-- A sublinear order budget on the actual finite actions implies the
eventual literal dichotomy used by large primitive orbit deletion. -/
theorem large_primitive_order_dichotomy_of_uniform {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) (h : UniformPrimitiveOrderBudget q) :
    LargePrimitiveOrderDichotomy := by
  filter_upwards [exponent_le_largeOrbitOrderCutoff hq,eventually_ge_atTop 2] with w hcost hw
  intro U hU
  let : IsPreprimitive U (Fin w) := hU
  let e := Finite.equivFin (Fin w)
  rcases h U (Fin w) (by simpa only [Nat.card_fin] using hw) with ho | ⟨_,ha⟩
  · exact Or.inl ((by simpa only [Nat.card_fin] using ho : Nat.card U ≤ 2^(q w)).trans hcost)
  · refine Or.inr (fun σ hσ => ?_)
    let τ := e.altCongrHom ⟨σ,hσ⟩
    obtain ⟨u,hu⟩ := ha τ.property
    change e.permCongrHom u.val = e.permCongrHom σ at hu
    exact (e.permCongrHom.injective hu) ▸ u.property

end Erdos1162

/-- info: 'Erdos1162.original_minimal_block_order_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.original_minimal_block_order_dichotomy

/-- info: 'Erdos1162.large_primitive_order_dichotomy_of_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_primitive_order_dichotomy_of_uniform
