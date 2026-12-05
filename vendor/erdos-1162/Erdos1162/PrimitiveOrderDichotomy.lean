module

public import Erdos1162.UniformPrimitiveOrder
public import Erdos1162.BabaiUniprimitive
public import Erdos1162.PyberPrimitiveOrder

/-!
# Uniform order dichotomy for primitive groups

`uniform_primitive_order_budget` gives `q` satisfying `BlockOrderLogSublinear` such that every
finite faithful primitive action of degree `n ≥ 2` has order at most `2^(q n)` or has `n ≥ 5` and
image containing the natural alternating group. `large_primitive_order_dichotomy` gives the eventual
order dichotomy. For some cutoff `W`, `large_primitive_orbit_recurrence` bounds the family ratio for
subgroups with a primitive orbit of width in `[W,n]` eventually by `2·2^(-n/256)/n` times the sum of
the earlier total ratios.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- The finite prefix can be absorbed into a fixed multiplier of the
primitive order budget. This covers every finite faithful primitive action. -/
theorem uniform_primitive_order_budget :
    ∃ q : ℕ → ℕ, BlockOrderLogSublinear q ∧ UniformPrimitiveOrderBudget q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (two_pretransitive_order_le_budget.and (eventually_ge_atTop 5))
  let q (w : ℕ) := if w < N then w.factorial else (3+1)*primitiveOrderBudget w
  have hq : BlockOrderLogSublinear q := by
    intro ε hε
    filter_upwards [primitive_order_block_budget_mul 3 ε hε, eventually_ge_atTop N] with w hw hNw
    simpa only [q,ite_eq_right (not_lt.mpr hNw)] using hw
  refine ⟨q,hq,uniform_primitive_order_budget_of_labelled ?_⟩
  intro w U hU _
  let : IsPreprimitive U (Fin w) := hU
  by_cases h : w < N
  · left
    rw [show q w = w.factorial from ite_eq_left h]
    have hcard := Nat.card_le_card_of_injective (Subtype.val : U → Perm (Fin w)) Subtype.val_injective
    rw [Nat.card_perm,Nat.card_fin] at hcard
    exact hcard.trans (Nat.lt_two_pow_self (n := w.factorial)).le
  · rw [show q w = (3+1)*primitiveOrderBudget w from ite_eq_right h]
    by_cases htwo : IsMultiplyPretransitive U (Fin w) 2
    · by_cases ha : alternatingGroup (Fin w) ≤ U
      · exact Or.inr ⟨(hN w (Nat.le_of_not_gt h)).2,ha⟩
      · exact Or.inl (((hN w (Nat.le_of_not_gt h)).1 U htwo ha).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3+1))))
    · have hw : 3 ≤ Fintype.card (Fin w) := by
        rw [Fintype.card_fin]
        exact (by decide : 3 ≤ 5).trans (hN w (Nat.le_of_not_gt h)).2
      have hb := babai_card_le_of_uniprimitive (G := U) hw htwo
      rw [Nat.card_fin] at hb
      exact Or.inl (hb.trans (babai_power_le_primitive_order_budget w))

/-- The eventual natural-alternating or small-order dichotomy for all
primitive permutation groups. -/
theorem large_primitive_order_dichotomy : LargePrimitiveOrderDichotomy := by
  obtain ⟨q,hq,hU⟩ := uniform_primitive_order_budget
  exact large_primitive_order_dichotomy_of_uniform hq hU

/-- All sufficiently large primitive orbits satisfy the forward row used
in the ordinary coarse-count bootstrap. -/
theorem large_primitive_orbit_recurrence :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n,
      HasTransitiveOrbitWith w (fun U => IsPreprimitive U (Fin w)) H) ≤
        2*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  large_primitive_orbit_recurrence_of_order_dichotomy large_primitive_order_dichotomy

end Erdos1162

/-- info: 'Erdos1162.uniform_primitive_order_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.uniform_primitive_order_budget

/-- info: 'Erdos1162.large_primitive_orbit_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_primitive_orbit_recurrence
