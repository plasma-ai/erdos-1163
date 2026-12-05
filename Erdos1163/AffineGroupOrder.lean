module

public import Erdos1162.BinaryAffineOrder
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Affine order bound for primitive groups

A finite group `G` acting faithfully and primitively on `X` with a nontrivial abelian minimal normal
subgroup has degree `|X| = p ^ a` for a prime `p` and `a ∈ ℕ`, and `|G|` divides
`p ^ (a (a + 1) / 2) ∏_{i<a} (p ^ (i + 1) - 1)`, the order of the full affine group on `p ^ a`
points (`exists_primitive_affine_order_dvd`). A private lemma rewrites
`p ^ a ∏_{i<a} (p ^ a - p ^ i)` in this product form.
-/

@[expose] public section

open Erdos1162 MulAction
open scoped IsMulCommutative

namespace Erdos1163

private theorem affine_order_formula (p a : ℕ) :
    p ^ a * (∏ i : Fin a, (p ^ a - p ^ (i : ℕ))) =
      p ^ (a * (a + 1) / 2) * ∏ i ∈ Finset.range a, (p ^ (i + 1) - 1) := by
  rw [← Finset.prod_range (fun i : ℕ => p ^ a - p ^ i)]
  have hfactor : (∏ i ∈ Finset.range a, (p ^ a - p ^ i)) =
      ∏ i ∈ Finset.range a, (p ^ i * (p ^ (a - i) - 1)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.mul_sub_left_distrib, pow_mul_pow_sub p (Finset.mem_range.mp hi).le, mul_one]
  have hreflect : (∏ i ∈ Finset.range a, (p ^ (a - i) - 1)) =
      ∏ i ∈ Finset.range a, (p ^ (i + 1) - 1) := by
    rw [← Finset.prod_range_reflect (fun i => p ^ (i + 1) - 1) a]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show a - 1 - i + 1 = a - i by omega]
  rw [hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hreflect, ← mul_assoc,
    ← pow_add, add_comm a, ← Finset.sum_range_succ (fun i => i), Finset.sum_range_id]
  simp [mul_comm a (a + 1)]

/-- An abelian minimal normal subgroup of a primitive group gives an affine
degree and an order dividing that of the corresponding full affine group. -/
theorem exists_primitive_affine_order_dvd {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ p a : ℕ, p.Prime ∧ Nat.card X = p ^ a ∧
      Nat.card G ∣ p ^ (a * (a + 1) / 2) * ∏ i ∈ Finset.range a, (p ^ (i + 1) - 1) := by
  obtain ⟨p, hp, _, hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  let : Fact p.Prime := ⟨hp⟩
  replace hpow : ∀ y : N, y ^ p = 1 := fun y => Subtype.ext (by simpa using hpow y y.property)
  let := zmodModule hpow
  let a := Module.finrank (ZMod p) (Additive N)
  have hdegree : Nat.card X = p ^ a :=
    primitive_affine_degree_eq_prime_pow_finrank hP x N hne hpow
  refine ⟨p, a, hp, hdegree, ?_⟩
  have hdim : letI := zmodModule hpow; Module.finrank (ZMod p) (Additive N) = a := by
    rfl
  obtain ⟨f, hf⟩ := primitive_affine_stabilizer_linear_chart hP x N hne hpow hdim
  let e : Matrix.GeneralLinearGroup (Fin a) (ZMod p) ≃*
      ((Fin a → ZMod p) ≃ₗ[ZMod p] (Fin a → ZMod p)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  have hdiv := Subgroup.card_dvd_of_injective (e.symm.toMonoidHom.comp f) (e.symm.injective.comp hf)
  have hlin : Nat.card (stabilizer G x) ∣ ∏ i : Fin a, (p ^ a - p ^ (i : ℕ)) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod p) a, ZMod.card] at hdiv
    exact hdiv
  have hN : Nat.card N = p ^ a :=
    (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hne)).trans hdegree
  have hG := (primitive_affine_isComplement_stabilizer hP x N hne).card_mul_card
  rw [hN] at hG
  rw [← affine_order_formula, ← hG]
  exact Nat.mul_dvd_mul_left _ hlin

end Erdos1163

/-- info: 'Erdos1163.exists_primitive_affine_order_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_primitive_affine_order_dvd
