module

public import Erdos1163.OrderDecompositionArithmetic
public import Erdos1163.AffineGroupOrder
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Prime weight of affine primitive groups

For prime `p` and `a ∈ ℕ`, the full affine group on the vector space of dimension `a` over `ZMod p`
has order `p^(a*(a+1)/2) * ∏_{i<a} (p^(i+1)-1)` and prime weight at most `3*p^a`
(`primeWeight_affine_order`). Hence a finite group `G` acting faithfully and primitively on `X` with
a nontrivial abelian minimal normal subgroup satisfies `primeWeight |G| ≤ 3*|X|`
(`primitive_affine_primeWeight_le`).
-/

@[expose] public section

namespace Erdos1163

private theorem primeWeight_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    primeWeight (p ^ a) = (p - 1) * a := by
  change (p ^ a).factorization.sum (fun q v => (q - 1) * v) = (p - 1) * a
  rw [Nat.factorization_pow, hp.factorization, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  exact Finsupp.sum_single_index (Nat.mul_zero _)

private theorem primeWeight_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) : primeWeight (∏ i ∈ s, f i) = ∑ i ∈ s, primeWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      primeWeight_mul (hf i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- The order of the full affine group on `p ^ a` points has prime weight
at most three times its degree. -/
theorem primeWeight_affine_order {p : ℕ} (hp : p.Prime) (a : ℕ) :
    primeWeight (p ^ (a * (a + 1) / 2) * ∏ i ∈ Finset.range a, (p ^ (i + 1) - 1)) ≤
      3 * p ^ a := by
  have hpow (i : ℕ) : 2 ≤ p ^ (i + 1) := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (i + 1) := pow_le_pow_right₀ hp.one_lt.le (by omega)
  have hpos (i : ℕ) (_ : i ∈ Finset.range a) : p ^ (i + 1) - 1 ≠ 0 := by
    have := hpow i
    omega
  have htriangle : a * (a + 1) / 2 = ∑ i ∈ Finset.range a, (i + 1) := by
    have h := Finset.sum_range_id (a + 1)
    rw [Finset.sum_range_succ'] at h
    simpa only [add_zero, Nat.add_sub_cancel] using (mul_comm a (a + 1) ▸ h.symm : _)
  have hgeom := geom_sum_mul_of_one_le hp.one_lt.le a
  have hsum : ∑ i ∈ Finset.range a, p ^ i ≤ p ^ a - 1 := by
    rw [← hgeom]
    exact Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega)
  have hchar : (p - 1) * (a * (a + 1) / 2) ≤ p ^ a := by
    calc
      _ = (∑ i ∈ Finset.range a, (i + 1)) * (p - 1) := by rw [htriangle, mul_comm]
      _ ≤ (∑ i ∈ Finset.range a, p ^ i) * (p - 1) := by
        apply Nat.mul_le_mul_right
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact i.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le i)
      _ = p ^ a - 1 := hgeom
      _ ≤ p ^ a := Nat.sub_le _ _
  have hrest : ∑ i ∈ Finset.range a, primeWeight (p ^ (i + 1) - 1) ≤ 2 * p ^ a := by
    calc
      _ ≤ ∑ i ∈ Finset.range a, p ^ (i + 1) := by
        exact Finset.sum_le_sum (fun i _ =>
          (primeWeight_le_sub_one _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
      _ = (∑ i ∈ Finset.range a, p ^ i) * p := by simp only [pow_succ, Finset.sum_mul]
      _ = (∑ i ∈ Finset.range a, p ^ i) * ((p - 1) + 1) := by
        rw [Nat.sub_add_cancel hp.one_lt.le]
      _ = (∑ i ∈ Finset.range a, p ^ i) * (p - 1) + ∑ i ∈ Finset.range a, p ^ i := by
        rw [mul_add, mul_one]
      _ ≤ 2 * p ^ a := by rw [hgeom]; omega
  rw [primeWeight_mul (pow_ne_zero _ hp.ne_zero) (Finset.prod_ne_zero_iff.mpr hpos),
    primeWeight_prime_pow hp, primeWeight_prod _ _ hpos]
  omega

open scoped IsMulCommutative in
/-- A faithful primitive action with an abelian minimal normal subgroup
has prime weight at most three times its degree. -/
theorem primitive_affine_primeWeight_le {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : MulAction.IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    primeWeight (Nat.card G) ≤ 3 * Nat.card X := by
  obtain ⟨p, a, hp, hX, hG⟩ := exists_primitive_affine_order_dvd hP x N hne hmin
  have hpos (i : ℕ) (_ : i ∈ Finset.range a) : p ^ (i + 1) - 1 ≠ 0 := by
    have h := pow_le_pow_right₀ hp.one_lt.le (show 1 ≤ i + 1 by omega)
    rw [pow_one] at h
    have := hp.two_le
    omega
  rw [hX]
  exact (primeWeight_le_of_dvd
    (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Finset.prod_ne_zero_iff.mpr hpos)) hG).trans
    (primeWeight_affine_order hp a)

end Erdos1163
