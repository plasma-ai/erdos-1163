module

public import Erdos1162.PrimitiveCommutativeMinimalNormal
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Ring

/-!
# Order of primitive groups with an elementary abelian normal subgroup

`card_le_of_preprimitive_elementary_normal` shows that a finite faithful primitive group with a
nontrivial abelian normal subgroup of exponent dividing a prime `p` has degree `p^d` and order at
most `p^(d(d+1))`: the normal subgroup is regular, and a point stabilizer acts faithfully on it by
linear maps determined by their values on a basis.
-/

@[expose] public section

set_option autoImplicit false

open MulAction
open scoped IsMulCommutative

namespace Erdos1162

/-- A faithful primitive group with a nontrivial abelian normal subgroup of
prime exponent `p` has degree `p ^ d` and order at most `p ^ (d * (d + 1))`:
the normal subgroup is regular, and a point stabilizer acts faithfully on it
by linear maps, which are fixed by their values on a basis. -/
theorem card_le_of_preprimitive_elementary_normal {G X : Type*} [Group G] [Finite G]
    [Finite X] [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X)
    (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    {p : ℕ} (hp : p.Prime) (hpow : ∀ n : N, n ^ p = 1) :
    ∃ d : ℕ, Nat.card X = p ^ d ∧ Nat.card G ≤ p ^ (d * (d + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsPretransitive G X := hP.toIsPretransitive
  let ev := primitive_commutative_normal_eval_equiv hP x N hN
  let := zmodModule hpow
  have : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  set d := Module.finrank (ZMod p) (Additive N)
  have hcardN : Nat.card N = p ^ d := by
    rw [Nat.card_congr (Additive.ofMul : N ≃ Additive N),
      Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  refine ⟨d, (Nat.card_congr ev).symm.trans hcardN, ?_⟩
  let b := Module.finBasis (ZMod p) (Additive N)
  let Φ (g : stabilizer G x) (i : Fin d) : Additive N :=
    conjRepresentation N p (g : G) (b i)
  have hΦinj : Function.Injective Φ := by
    intro g g' hgg'
    have hlin : conjRepresentation N p (g : G) = conjRepresentation N p (g' : G) :=
      b.ext fun i => congrFun hgg' i
    have hconj (n : N) : (g : G) * n * (g : G)⁻¹ = (g' : G) * n * (g' : G)⁻¹ := by
      have hv := LinearMap.congr_fun hlin (Additive.ofMul n)
      simp only [conjRepresentation_apply_eq_ofMul, toMul_ofMul] at hv
      have hv' := congrArg (fun v : Additive N => ((v.toMul : N) : G)) hv
      simpa only [toMul_ofMul, MulAut.conjNormal_apply] using hv'
    refine Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun y => ?_)
    obtain ⟨n, rfl⟩ := ev.surjective y
    rw [primitive_commutative_normal_eval_equiv_apply, Subgroup.smul_def]
    have hshift (c : G) (hc : c • x = x) : c • (n : G) • x = (c * n * c⁻¹) • x := by
      have hinv : c⁻¹ • x = x := inv_smul_eq_iff.mpr hc.symm
      rw [mul_smul, mul_smul, hinv]
    rw [hshift g (mem_stabilizer_iff.mp g.2), hshift g' (mem_stabilizer_iff.mp g'.2), hconj]
  have hstab : Nat.card (stabilizer G x) ≤ p ^ (d * d) := by
    have hle := Nat.card_le_card_of_injective Φ hΦinj
    rwa [Nat.card_fun, Nat.card_fin, ← Nat.card_congr (Additive.ofMul : N ≃ Additive N),
      hcardN, ← pow_mul] at hle
  calc Nat.card G = Nat.card (stabilizer G x) * (stabilizer G x).index :=
        (Subgroup.card_mul_index _).symm
    _ = Nat.card (stabilizer G x) * Nat.card X := by rw [index_stabilizer_of_transitive]
    _ ≤ p ^ (d * d) * p ^ d := Nat.mul_le_mul hstab ((Nat.card_congr ev).symm.trans hcardN).le
    _ = p ^ (d * (d + 1)) := by rw [← pow_add, mul_add, mul_one]

end Erdos1162
