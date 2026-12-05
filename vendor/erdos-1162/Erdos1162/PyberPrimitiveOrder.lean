module

public import Erdos1162.PrimitiveOrderBudget
public import Erdos1162.BochertMotion
public import Erdos1162.GreedyHalving
public import Erdos1162.OrderFromMotion
public import Erdos1162.PyberHighOrder
public import Erdos1162.PyberSplitting

/-!
# Order bound for doubly transitive groups

For all sufficiently large `n`, `two_pretransitive_order_le_budget` bounds the order of every
`2`-transitive subgroup of `S_n` omitting `A_n` by `2^(2·primitiveOrderBudget n)`. Consequently,
`two_pretransitive_large_order_dichotomy` shows that every `2`-transitive subgroup in sufficiently
large degree `w` has order at most `largeOrbitOrderCutoff w` or contains `A_w`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction

namespace Erdos1162

private theorem card_le_budget_of_halving_power {n : ℕ} {s : ℕ}
    (hs : s ≤ 4*2^(Nat.log 2 n/4)*2^(Nat.log 2 n/4)) :
    n^(s*(2*Nat.log 2 n+2)) ≤ 2^(2*primitiveOrderBudget n) := by
  let l := Nat.log 2 n
  let k := 2^(l/4)
  have hn : n ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hk : k*k ≤ 2^(l/2) := by
    change 2^(l/4)*2^(l/4) ≤ 2^(l/2)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs' : s ≤ 4*2^(l/2) := by
    apply hs.trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hk
  calc
    _ ≤ (2^(l+1))^(s*(2*l+2)) := Nat.pow_le_pow_left hn _
    _ = 2^((l+1)*(s*(2*l+2))) := (pow_mul ..).symm
    _ ≤ 2^(2*primitiveOrderBudget n) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ (l+1)*((4*2^(l/2))*(2*l+2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs')
        _ = 2*primitiveOrderBudget n := by unfold primitiveOrderBudget; change _ = 2*(4*(l+1)^2*2^(l/2)); ring

/-- A large doubly transitive action that omits the natural alternating
group meets the same order budget as in the uniprimitive case. -/
theorem two_pretransitive_order_le_budget :
    ∀ᶠ n : ℕ in atTop, ∀ U : Subgroup (Perm (Fin n)), IsMultiplyPretransitive U (Fin n) 2 →
      ¬ alternatingGroup (Fin n) ≤ U → Nat.card U ≤ 2^(2*primitiveOrderBudget n) := by
  filter_upwards [PyberHighOrder.high_order_alternating_perm_scaled_eventually,
    eventually_ge_atTop 2] with n hn hn₂
  intro U htwo hAlt
  let k := 2^(Nat.log 2 n/4)
  obtain ⟨p,_,hp⟩ := hn
  change n^10 < orderOf p at hp
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have horder (g : U) : orderOf g ≤ n^10 := by
    simpa only [Nat.card_fin] using OrderFromMotion.orderOf_le_card_pow_of_motion 10
      (bochert_nat_card_motion_of_two_pretransitive U htwo hAlt) g
  have hsection (H : Subgroup U) (f : H →* Perm (Fin k)) : ¬ Function.Surjective f := by
    intro h
    obtain ⟨g,rfl⟩ := h p
    have hdiv := Nat.le_of_dvd (orderOf_pos g) (orderOf_map_dvd f g)
    rw [← orderOf_injective H.subtype Subtype.val_injective g] at hdiv
    exact (not_lt_of_ge (hdiv.trans (horder g.val))) hp
  obtain ⟨s,hs,hhalf⟩ := GreedyHalving.exists_halving_set (G := U) (X := Fin n) (k := k) (Nat.two_pow_pos _)
    (by simpa only [Nat.card_fin] using hn₂) hsection
  have h := PyberSplitting.card_group_le_of_halving_finset htwo s hhalf
  rw [Nat.card_fin] at h
  exact h.trans (card_le_budget_of_halving_power hs)

/-- The full doubly transitive branch of the primitive order dichotomy. -/
theorem two_pretransitive_large_order_dichotomy :
    ∀ᶠ w : ℕ in atTop, ∀ U : Subgroup (Perm (Fin w)), IsMultiplyPretransitive U (Fin w) 2 →
      Nat.card U ≤ largeOrbitOrderCutoff w ∨ alternatingGroup (Fin w) ≤ U := by
  filter_upwards [two_pretransitive_order_le_budget,
    exponent_le_largeOrbitOrderCutoff (primitive_order_block_budget_mul 1)] with w hw hcutoff
  intro U hU
  by_cases hAlt : alternatingGroup (Fin w) ≤ U
  · exact Or.inr hAlt
  · exact Or.inl ((hw U hU hAlt).trans hcutoff)

end Erdos1162

/-- info: 'Erdos1162.two_pretransitive_large_order_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.two_pretransitive_large_order_dichotomy
