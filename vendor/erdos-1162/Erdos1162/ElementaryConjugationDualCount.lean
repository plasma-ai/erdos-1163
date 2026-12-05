module

public import Erdos1162.ConjugationRepresentation
public import Erdos1162.MinimalNormalSubgroup
public import Erdos1162.ElementaryKernelLiftBudget

/-!
# Character tests from the dual conjugation representation

If `π : U → Q` has elementary abelian `p`-kernel and every subrepresentation of its conjugation dual
needs at most `t` generators, conjugates of `t` characters cut out each invariant kernel subgroup.
For fixed `P,a,m` with `m > 0`, some `M > 0` works for every prime `p ≤ P`. If `π` is onto,
`|ker π| ≤ p^(a s)`, `M t ≤ s` and `M rank(Q) ≤ s`, every `J ≤ S_b` satisfies
`|OrbitQuotientMap J U| ≤ 2^⌊s(s+b)/m⌋ |OrbitQuotientMap J Q|`
(`conjRepresentation_quotient_maps_budget`).
-/

public section

set_option autoImplicit false

open scoped IsMulCommutative

namespace Erdos1162

/-- Uniform generators in the dual of the actual conjugation representation
give separating characters for all invariant quotients of the kernel. -/
theorem conjRepresentation_separates_kernel_quotients {U Q : Type}
    [Group U] [Group Q] (π : U →* Q) [IsMulCommutative π.ker]
    (p : ℕ) [Fact p.Prime] (hpow : ∀ k : π.ker, k^p = 1) {t : ℕ}
    (hgen : letI := zmodModule hpow
      SubrepresentationsGeneratedByAtMost (conjRepresentation π.ker p).dual t) :
    OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) t := by
  let := zmodModule hpow
  let e : π.ker ≃* Multiplicative (Additive π.ker) := MulEquiv.refl π.ker
  exact separates_of_dual_generators p π e (conjRepresentation π.ker p) id
    (fun g k => by rw [conjRepresentation_apply_eq_ofMul]; rfl) hgen

/-- The local lift budget applied to the actual conjugation representation
uses the same kernel and quotient as the original homomorphism. -/
theorem conjRepresentation_quotient_maps_budget (P a m : ℕ) (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ ∀ {p : ℕ} [Fact p.Prime], p ≤ P →
      ∀ {s b t : ℕ} {U Q : Type} [Group U] [Finite U] [Group Q] [Finite Q]
      (π : U →* Q) [IsMulCommutative π.ker],
      Function.Surjective π →
      ∀ (hpow : ∀ k : π.ker, k^p = 1),
      (letI := zmodModule hpow;
        SubrepresentationsGeneratedByAtMost (conjRepresentation π.ker p).dual t) →
      Nat.card π.ker ≤ p^(a*s) → M*t ≤ s → M*Group.rank Q ≤ s →
      ∀ J : Subgroup (Equiv.Perm (Fin b)),
        Nat.card (OrbitQuotientMap J U) ≤ 2^(s*(s+b)/m) * Nat.card (OrbitQuotientMap J Q) := by
  obtain ⟨M,hM,hbudget⟩ := elementary_kernel_lift_budget P a m hm
  refine ⟨M,hM,?_⟩
  intro p _ hp s b t U Q _ _ _ _ π _ hπ hpow hgen hcard ht hr J
  let := zmodModule hpow
  let : Finite (Additive π.ker) := inferInstanceAs (Finite π.ker)
  let : Module.Finite (ZMod p) (Additive π.ker) := Module.Finite.of_finite
  let e : π.ker ≃* Multiplicative (Additive π.ker) := MulEquiv.refl π.ker
  have hsep := conjRepresentation_separates_kernel_quotients π p hpow hgen
  apply (elementary_kernel_quotient_maps_le (V := Additive π.ker) p π hπ e hsep J).trans
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (p^(a*s))^(t+Group.rank Q)*p^((b+1)*t) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard _)
    _ = p^(a*s*(t+Group.rank Q)+(b+1)*t) := by rw [← pow_mul, ← pow_add]
    _ ≤ P^(a*s*(t+Group.rank Q)+(b+1)*t) := Nat.pow_le_pow_left hp _
    _ ≤ _ := hbudget s b t (Group.rank Q) ht hr

end Erdos1162

/-- info: 'Erdos1162.conjRepresentation_quotient_maps_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.conjRepresentation_quotient_maps_budget
