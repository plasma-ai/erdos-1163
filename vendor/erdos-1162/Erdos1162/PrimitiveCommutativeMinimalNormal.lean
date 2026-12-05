module

public import Erdos1162.ConjugationRepresentation
public import Erdos1162.MinimalNormalSubgroup
public import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.PGroup

/-!
# Abelian minimal normal subgroups of primitive groups

Every finite nontrivial group has a nontrivial minimal normal subgroup
(`exists_nontrivial_minimal_normal_subgroup`). In a faithful primitive action, evaluation at a point
is a bijection `primitive_commutative_normal_eval_equiv` from a nontrivial abelian normal subgroup
onto the points, and when that subgroup is minimal normal the degree is a prime power
(`primitive_commutative_minimal_normal_degree_prime_power`).
-/

public section

set_option autoImplicit false

open MulAction
open scoped IsMulCommutative

namespace Erdos1162

/-- A finite nontrivial group has a nontrivial minimal normal subgroup. -/
theorem exists_nontrivial_minimal_normal_subgroup (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
  classical
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨N,hN,hmin⟩ := S.toFinite.exists_minimal (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  refine ⟨N,hN.1,hN.2,fun M hM hMN => ?_⟩
  by_cases h : M = ⊥
  · exact Or.inl h
  · exact Or.inr (le_antisymm hMN (hmin ⟨hM,h⟩ hMN))

/-- Evaluating a nontrivial commutative normal subgroup at a point gives
an equivalence with the points of a faithful primitive action. -/
@[expose] noncomputable def primitive_commutative_normal_eval_equiv {G X : Type*}
    [Group G] [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X)
    (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥) : N ≃ X := by
  let := hP
  have hfixed : fixedPoints N X ≠ Set.univ := by
    intro h
    apply hN
    apply bot_unique
    intro n hn
    let a : N := ⟨n,hn⟩
    have ha : a = 1 := by
      apply eq_of_smul_eq_smul (α := X)
      intro y
      have hy : y ∈ fixedPoints N X := by rw [h]; exact Set.mem_univ _
      rw [one_smul]
      exact (mem_fixedPoints.mp hy) a
    exact congrArg Subtype.val ha
  let : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  let f (a : N) : X := a • x
  have hf : Function.Injective f := by
    intro a b h
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := exists_smul_eq N x y
    change a • x = b • x at h
    rw [← mul_smul,← mul_smul,mul_comm' a g,mul_comm' b g,mul_smul,mul_smul,h]
  exact Equiv.ofBijective f ⟨hf,fun y => exists_smul_eq N x y⟩

@[simp] theorem primitive_commutative_normal_eval_equiv_apply {G X : Type*}
    [Group G] [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X)
    (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥) (n : N) :
    primitive_commutative_normal_eval_equiv hP x N hN n = n • x := rfl

/-- A nontrivial commutative minimal normal subgroup forces prime-power
degree in the actual faithful primitive action. -/
theorem primitive_commutative_minimal_normal_degree_prime_power {G X : Type*}
    [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X)
    (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ p d : ℕ, p.Prime ∧ Nat.card X = p^d := by
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  let : Fact p.Prime := ⟨hp⟩
  have hpG : IsPGroup p N := fun a => ⟨1,Subtype.ext (by simpa using hpow a a.2)⟩
  obtain ⟨d,hd⟩ := IsPGroup.iff_card.mp hpG
  exact ⟨p,d,hp,(Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hN)).symm.trans hd⟩

/-- info: 'Erdos1162.primitive_commutative_minimal_normal_degree_prime_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_commutative_minimal_normal_degree_prime_power

end Erdos1162
