module

public import Erdos1163.PrimitiveOrderFactors
import Erdos1163.CoordinateOrderFactors
import Erdos1163.IntransitiveOrderSplit
import Erdos1163.OrderDecompositionArithmetic
import Erdos1163.PrimitiveBlockCoordinates
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Subgroup order decompositions from primitive factors

Suppose a property `D b m` holds for `m = 1` at every budget, persists when budgets increase, and
holds for products at the sum of their budgets. If `D (B*(d-1)) |N|` holds for every `N ◁ P ◁ Q`
with `Q` primitive of degree `2 ≤ d ≤ n`, every attainable order `m` in `S_n` satisfies
`D (B*(n-1)) m` (`subgroup_order_property_of_primitive_factors`). Assuming
`PrimitiveFactorOrderDecomposition B` gives `OrderDecomposition (B*n) m`, while
`PrimitivePrimeWeightBound C` gives budget `(2*C+24)*n`.
-/

@[expose] public section

open Equiv Erdos1162 MulAction
open scoped Pointwise

namespace Erdos1163

private theorem block_kernel_order_property {B : ℕ} {property : ℕ → ℕ → Prop}
    (hone : ∀ b, property b 1)
    (hmul : ∀ {b c m k}, property b m → property c k → property (b + c) (m * k))
    {A X : Type} [Group A] [Finite A] [Finite X] [MulAction A X]
    [IsPretransitive A X] [FaithfulSMul A X] {x₀ : X} {U : Set X}
    (hU : IsMinimalBlock A x₀ U)
    (hfactor : ∀ {N P : Subgroup (Perm U)}, N ≤ P → P ≤ inducedGroup (stabilizer A U) U →
      (N.subgroupOf P).Normal → (P.subgroupOf (inducedGroup (stabilizer A U) U)).Normal →
      property (B * (Nat.card U - 1)) (Nat.card N)) :
    property (Nat.card (blockSystem A U) * (B * (Nat.card U - 1)))
      (Nat.card (toPermHom A (blockSystem A U)).ker) := by
  classical
  let π := toPermHom A (blockSystem A U)
  let _ : Fintype (blockSystem A U) := Fintype.ofFinite _
  obtain ⟨f, hf, hnormal⟩ := exists_block_kernel_coordinate_homs hU
  let L := inducedGroup (stabilizer A U) U
  let g (i : blockSystem A U) : π.ker →* Perm U := L.subtype.comp (f i)
  have hg : Function.Injective (fun (a : π.ker) i => g i a) := by
    intro a c hac
    apply hf
    funext i
    exact Subtype.ext (congrFun hac i)
  obtain ⟨N, hN, hcard⟩ := exists_coordinate_order_factors g hg
  have hpositive (i : blockSystem A U) :
      property (B * (Nat.card U - 1)) (Nat.card (N i)) := by
    obtain ⟨hNP, hNnormal⟩ := hN i
    have hPQ : (g i).range ≤ L := by
      rintro _ ⟨a, rfl⟩
      exact (f i a).property
    have hrange : ((g i).range).subgroupOf L = (f i).range := by
      ext x
      change (x : Perm U) ∈ (g i).range ↔ x ∈ (f i).range
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, Subtype.ext ha⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, rfl⟩
    have hPnormal : (((g i).range).subgroupOf L).Normal := by
      rw [hrange]
      exact hnormal i
    exact hfactor hNP hPQ hNnormal hPnormal
  have hprod (s : Finset (blockSystem A U)) :
      property (∑ _ ∈ s, B * (Nat.card U - 1)) (∏ i ∈ s, Nat.card (N i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using hone 0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact hmul (hpositive i) ih
  change property _ (Nat.card π.ker)
  rw [hcard]
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, ← Nat.card_eq_fintype_card] using
    hprod Finset.univ

/-- A budgeted property of subgroup orders follows from its primitive cases
when it is preserved by products and by increasing the budget. -/
theorem subgroup_order_property_of_primitive_factors {B n : ℕ} {D : ℕ → ℕ → Prop}
    (hone : ∀ b, D b 1)
    (hmul : ∀ {b c m k}, D b m → D c k → D (b + c) (m * k))
    (hmono : ∀ {b c m}, D b m → b ≤ c → D c m)
    (hfactor : ∀ {X : Type} [Finite X] {N P Q : Subgroup (Perm X)},
      2 ≤ Nat.card X → Nat.card X ≤ n → IsPreprimitive Q X →
      N ≤ P → P ≤ Q → (N.subgroupOf P).Normal → (P.subgroupOf Q).Normal →
      D (B * (Nat.card X - 1)) (Nat.card N)) :
    ∀ m : ℕ, m ∈ attainableOrders n → D (B * (n - 1)) m := by
  classical
  have hby_degree (k : ℕ) : k ≤ n →
      ∀ (X : Type) [Finite X] (H : Subgroup (Perm X)), Nat.card X = k →
        D (B * (k - 1)) (Nat.card H) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk X _ H hX
      by_cases hsmall : k ≤ 1
      · have hcard := Subgroup.card_subgroup_dvd_card H
        rw [Nat.card_perm, hX, Nat.factorial_eq_one.mpr hsmall] at hcard
        rw [Nat.dvd_one.mp hcard]
        exact hone _
      have hd : 2 ≤ Nat.card X := by omega
      let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hd
      by_cases ht : IsPretransitive H X
      · let _ : IsPretransitive H X := ht
        by_cases hp : IsPreprimitive H X
        · have hnormal : (H.subgroupOf H).Normal := by
            rw [Subgroup.subgroupOf_self]
            infer_instance
          simpa only [hX] using hfactor hd (hX.le.trans hk) hp le_rfl le_rfl hnormal hnormal
        · let x₀ : X := Classical.choice inferInstance
          obtain ⟨U, hU⟩ := exists_isMinimalBlock hp x₀
          let π := toPermHom H (blockSystem H U)
          let r := Nat.card (blockSystem H U)
          let d := Nat.card U
          have hr : r < k := hU.card_blockSystem_lt_card.trans_eq hX
          have htop : D (B * (r - 1)) (Nat.card π.range) :=
            ih r hr (hr.le.trans hk) (blockSystem H U) π.range rfl
          have hker : D (r * (B * (d - 1))) (Nat.card π.ker) := by
            have hcap := (hU.card_lt_card.trans_eq hX).le.trans hk
            exact block_kernel_order_property hone hmul hU
              (hfactor hU.two_le_card hcap hU.isPreprimitive_inducedGroup)
          have hprod : r * d = k := by
            rw [mul_comm]
            exact hU.card_mul_card_blockSystem.trans hX
          have hd' : d - 1 + 1 = d := by have := hU.two_le_card; dsimp only [d]; omega
          have hr' : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hU.two_le_card_blockSystem
          have hdegree : (r - 1) + r * (d - 1) = k - 1 := by
            have h : r * (d - 1) + r = k := by
              calc
                r * (d - 1) + r = r * (d - 1 + 1) := by ring
                _ = k := by rw [hd', hprod]
            omega
          have hbudget : B * (r - 1) + r * (B * (d - 1)) = B * (k - 1) := by
            rw [← hdegree]
            ring
          have horder : Nat.card H = Nat.card π.range * Nat.card π.ker := by
            rw [mul_comm, Subgroup.card_ker_mul_card_range]
          rw [horder, ← hbudget]
          exact hmul htop hker
      · obtain ⟨Y, Z, hYfin, hZfin, P, Q, hY, hZ, hdegree, hcard⟩ :=
          exists_intransitive_order_split H ht
        let _ : Finite Y := hYfin
        let _ : Finite Z := hZfin
        have hYlt : Nat.card Y < k := by omega
        have hZlt : Nat.card Z < k := by omega
        have hP := ih (Nat.card Y) hYlt (hYlt.le.trans hk) Y P rfl
        have hQ := ih (Nat.card Z) hZlt (hZlt.le.trans hk) Z Q rfl
        have hbudget : B * (Nat.card Y - 1) + B * (Nat.card Z - 1) ≤ B * (k - 1) := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [hcard]
        exact hmono (hmul hP hQ) hbudget
  rintro m ⟨H, rfl⟩
  exact hby_degree n le_rfl (Fin n) H (Nat.card_fin n)

/-- A uniform decomposition budget on primitive factors gives a linear
budget for all orders attained by subgroups of the symmetric group. -/
theorem subgroup_order_decomposition_of_primitive_factors {B : ℕ}
    (hfactor : PrimitiveFactorOrderDecomposition B) :
    ∀ n m : ℕ, m ∈ attainableOrders n → OrderDecomposition (B * n) m := by
  intro n m hm
  have h := subgroup_order_property_of_primitive_factors (B := B)
    OrderDecomposition.one (@OrderDecomposition.mul) (@OrderDecomposition.mono)
    (fun hd _ hp hNP hPQ hN hP => hfactor hd hp hNP hPQ hN hP) m hm
  exact h.mono (Nat.mul_le_mul_left _ (Nat.sub_le n 1))

/-- A linear prime-weight bound for primitive actions that omit the natural
alternating group gives one linear factorial-decomposition budget for all
orders attained by subgroups of the symmetric group. -/
theorem subgroup_order_decomposition_of_primitive_weight {C : ℕ}
    (hweight : PrimitivePrimeWeightBound C) :
    ∀ n m : ℕ, m ∈ attainableOrders n → OrderDecomposition ((2 * C + 24) * n) m :=
  subgroup_order_decomposition_of_primitive_factors
    (primitiveFactorOrderDecomposition_of_primitive_weight hweight)

end Erdos1163
