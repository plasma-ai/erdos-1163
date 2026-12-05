module

public import Erdos1163.PrimitiveOrderFactors
public import Erdos1163.PrimitiveSocleConjugation
import Erdos1163.AffinePrimeWeight
import Erdos1163.DistinctOrderUpper
import Erdos1163.SimpleProductAutomorphisms
import Erdos1163.SimpleProductBudget
import Erdos1163.SimpleProductDegree
import Erdos1163.SocleOrderFactors
import Erdos1163.SubgroupOrderDecomposition
import Erdos1162.MinimalNormalSubgroup
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Ring

/-!
# Primitive factor budgets from a simple-group order bound

Defines `SimpleOrderBound C`: each centerless finite simple group has a lower bound `m ≥ 2` on its
proper subgroup indices such that the prime weight of its outer automorphism order is at most
`C * m` and, unless it is an alternating group of degree at most `m`, the prime weights of its order
and outer automorphism order sum to at most `C * m`. Assuming such a bound,
`PrimitiveFactorOrderDecomposition (2 * (7 + 2 * C))` holds
(`primitiveFactorOrderDecomposition_of_simple_order`), and hence `logCount n ≤ K √(n / log n)` for
some `K > 0` in large degree (`distinct_order_count_upper_of_simple_order`).
-/

@[expose] public section

open Equiv MulAction Erdos1162
open scoped IsMulCommutative

namespace Erdos1163

/-- Charge the order and outer automorphism order of a centerless finite
simple group to a lower bound on its proper subgroup indices. Alternating
groups can instead contribute their order as a factorial factor. -/
def SimpleOrderBound (C : ℕ) : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], IsCenterFree T →
    ∃ m : ℕ, 2 ≤ m ∧ (∀ J : Subgroup T, J ≠ ⊤ → m ≤ J.index) ∧
      ((∃ a : ℕ, 5 ≤ a ∧ a ≤ m ∧ Nonempty (T ≃* alternatingGroup (Fin a)) ∧
        primeWeight (MulAut.conj : T →* MulAut T).range.index ≤ C * m) ∨
        primeWeight (Nat.card T) + primeWeight (MulAut.conj : T →* MulAut T).range.index ≤ C * m)

private theorem simple_perfect_of_centerless {T : Type*} [Group T] [IsSimpleGroup T]
    (hT : IsCenterFree T) : Group.IsPerfect T := by
  refine ⟨(IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator T)).resolve_left ?_⟩
  intro h
  let _ := (commutator_eq_bot_iff T).mp h
  obtain ⟨a, ha⟩ := exists_ne (1 : T)
  exact ha (hT a (fun b => mul_comm' a b))

private theorem normal_isPretransitive {G X : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] [IsPreprimitive G X] (M : Subgroup G) [M.Normal] (hne : M ≠ ⊥) :
    IsPretransitive M X := by
  apply IsQuasiPreprimitive.isPretransitive_of_normal
  intro hfixed
  apply hne
  apply bot_unique
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply eq_of_smul_eq_smul (α := X)
  intro x
  have hx : x ∈ fixedPoints M X := hfixed ▸ Set.mem_univ x
  simpa only [Subgroup.smul_def, one_smul] using (mem_fixedPoints.mp hx) ⟨a, ha⟩

private theorem simple_product_residual_weight {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (x : X) (M : Subgroup G) [M.Normal]
    [IsPretransitive M X] (D : DirectPowerDecomposition M) {z : ℕ}
    (hz : z ∣ Nat.card (G ⧸ M)) :
    primeWeight z ≤ 7 * Nat.card X + D.n *
      primeWeight (MulAut.conj : D.T →* MulAut D.T).range.index := by
  have hT : IsCenterFree D.T := isCenterless_iff.mp inferInstance
  let r := D.n
  let I := (MulAut.conj : D.T →* MulAut D.T).range.index
  have hproduct : IsCenterFree (Fin r → D.T) := by
    intro a ha
    funext i
    exact hT (a i) (fun b => congrFun (ha (fun _ => b)) i)
  have hM : IsCenterFree M := by
    intro a ha
    apply D.equiv.injective
    rw [map_one]
    apply hproduct
    intro b
    obtain ⟨b, rfl⟩ := D.equiv.surjective b
    rw [← map_mul, ← map_mul, ha]
  let _ : Group.IsPerfect D.T := simple_perfect_of_centerless hT
  have hpow : 2 ^ r ≤ Nat.card X ^ 2 :=
    pow_le_sq_degree_of_perfect_product x D.equiv (fun J hJ => J.one_lt_index_of_ne_top hJ)
  obtain ⟨c, hc, hcX, hdiv⟩ := exists_quotient_order_dvd_mul_innerIndex x M hM
  rw [innerIndex_congr D.equiv hM hproduct] at hdiv
  have hdiv' : z ∣ c * (r.factorial * I ^ r) :=
    hz.trans (hdiv.trans (Nat.mul_dvd_mul_left _ (index_inner_simple_product_dvd hT)))
  have hI : I ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hIR := mul_ne_zero (Nat.factorial_ne_zero r) (pow_ne_zero r hI)
  calc
    _ ≤ primeWeight (c * (r.factorial * I ^ r)) := primeWeight_le_of_dvd (mul_ne_zero hc.ne' hIR) hdiv'
    _ = primeWeight c + (primeWeight r.factorial + r * primeWeight I) := by
      rw [primeWeight_mul hc.ne' hIR, primeWeight_mul (Nat.factorial_ne_zero r) (pow_ne_zero r hI),
        primeWeight_pow hI]
    _ ≤ 7 * Nat.card X + r * primeWeight I := by
      have hc' := (primeWeight_le_sub_one c).trans ((Nat.sub_le _ _).trans hcX)
      have hr' := primeWeight_factorial_le_six_mul_degree hpow
      omega

/-- A simple-group order bound gives decompositions for all primitive
factors, with alternating socle factors counted as exact factorials. -/
theorem primitiveFactorOrderDecomposition_of_simple_order {C : ℕ} (hsimple : SimpleOrderBound C) :
    PrimitiveFactorOrderDecomposition (2 * (7 + 2 * C)) := by
  classical
  intro X _ N P Q hd hprim hNP hPQ hN hP
  let d := Nat.card X
  have hd' : d ≤ 2 * (d - 1) := by omega
  refine OrderDecomposition.mono (B := (7 + 2 * C) * d) ?_ ?_
  · let _ : IsPreprimitive Q X := hprim
    let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hd
    let x : X := Classical.choice inferInstance
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨g, hg⟩ := exists_smul_eq Q x y
    let _ : Nontrivial Q := ⟨⟨g, 1, fun h => hy (hg.symm.trans (by rw [h, one_smul]))⟩⟩
    obtain ⟨M, hM, hne, hmin⟩ := exists_nontrivial_minimal_normal_subgroup Q
    let _ : M.Normal := hM
    by_cases hcomm : IsMulCommutative M
    · let _ := hcomm
      apply OrderDecomposition.of_primeWeight_le Nat.card_pos
      calc
        _ ≤ primeWeight (Nat.card Q) := primeWeight_le_of_dvd Nat.card_pos.ne'
          (Subgroup.card_dvd_of_le (hNP.trans hPQ))
        _ ≤ 3 * d := primitive_affine_primeWeight_le hprim x M hne hmin
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · let _ : IsPretransitive M X := normal_isPretransitive M hne
      obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hcomm hmin
      have hT : IsCenterFree D.T := isCenterless_iff.mp inferInstance
      let _ : Group.IsPerfect D.T := simple_perfect_of_centerless hT
      obtain ⟨m, hm, hindex, hbound⟩ := hsimple D.T hT
      let r := D.n
      let I := (MulAut.conj : D.T →* MulAut D.T).range.index
      have hrm : r * m ≤ 2 * d := mul_le_twice_degree_of_perfect_product x D.equiv hindex hm
      let L := N.subgroupOf Q
      let K := P.subgroupOf Q
      have hLK : L ≤ K := fun _ ha => hNP ha
      have hL : (L.subgroupOf K).Normal := (Subgroup.normal_subgroupOf_iff hLK).mpr
        fun a b ha hb => (Subgroup.normal_subgroupOf_iff hNP).mp hN a.val b.val ha hb
      have hcard : Nat.card L = Nat.card N :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hNP.trans hPQ)).toEquiv
      obtain ⟨k, hkr, hk⟩ := exists_card_inf_eq_simple_power hT D.equiv hLK hL hP
      obtain ⟨z, hz, hzcard⟩ := exists_order_factor_of_normal_intersection L M
      rw [hcard, hk] at hzcard
      have hzpos : 0 < z := by
        apply Nat.pos_of_ne_zero
        intro hz0
        have hN0 : Nat.card N ≠ 0 := Nat.card_pos.ne'
        apply hN0
        rw [hzcard, hz0, zero_mul]
      have hzW : primeWeight z ≤ 7 * d + r * primeWeight I :=
        simple_product_residual_weight x M D hz
      have hscale : (7 + 2 * C) * d = 7 * d + C * (2 * d) := by ring
      rw [hzcard]
      rcases hbound with ⟨a, ha, ham, ⟨e⟩, hI⟩ | hTI
      · let _ : Nontrivial (Fin a) := Finite.one_lt_card_iff_nontrivial.mp (by
          rw [Nat.card_fin]
          omega)
        have hcardT : Nat.card D.T = a.factorial / 2 := by
          rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
        rw [hcardT]
        refine ⟨k, z, fun _ => a, fun _ => (by omega : 2 ≤ a), hzpos, by simp, ?_, ?_⟩
        · have hka := (Nat.mul_le_mul hkr ham).trans hrm
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
          exact hka.trans (Nat.mul_le_mul_right _ (by omega))
        · rw [hscale]
          refine hzW.trans (Nat.add_le_add_left ?_ _)
          exact (Nat.mul_le_mul_left _ hI).trans
            (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hrm)
      · apply OrderDecomposition.of_primeWeight_le (Nat.mul_pos hzpos (pow_pos Nat.card_pos _))
        rw [primeWeight_mul hzpos.ne' (pow_ne_zero _ Nat.card_pos.ne'),
          primeWeight_pow Nat.card_pos.ne']
        calc
          _ ≤ (7 * d + r * primeWeight I) + r * primeWeight (Nat.card D.T) :=
            Nat.add_le_add hzW (Nat.mul_le_mul_right _ hkr)
          _ = 7 * d + r * (primeWeight (Nat.card D.T) + primeWeight I) := by ring
          _ ≤ 7 * d + r * (C * m) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hTI) _
          _ ≤ _ := by
            rw [hscale, mul_left_comm r C]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hrm) _
  · calc
      _ ≤ (7 + 2 * C) * (2 * (d - 1)) := Nat.mul_le_mul_left _ hd'
      _ = _ := by
        change _ = 2 * (7 + 2 * C) * (d - 1)
        ring

/-- The finite simple group order bound suffices for the sharp logarithmic
upper bound for the number of distinct subgroup orders. -/
theorem distinct_order_count_upper_of_simple_order {C : ℕ} (hsimple : SimpleOrderBound C) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ K * Real.sqrt ((n : ℝ) / Real.log n) :=
  distinct_order_count_upper_of_decomposition_proved _
    (subgroup_order_decomposition_of_primitive_factors
      (primitiveFactorOrderDecomposition_of_simple_order hsimple))

end Erdos1163

/-- info: 'Erdos1163.distinct_order_count_upper_of_simple_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.distinct_order_count_upper_of_simple_order
