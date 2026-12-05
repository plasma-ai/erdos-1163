module

public import Erdos1162.ElementaryConjugationDualCount
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.PrimeCharacterBound

/-!
# Character tests from dual capacity of a normal kernel

Let `p` be prime and `K` an elementary abelian normal `p`-subgroup of a finite group `U`. If every
subrepresentation of the dual conjugation representation on `K` needs at most `t` generators, there
is a constant `D` such that `|OrbitQuotientMap J U| ≤ D p^(⌊b/p⌋ t) |OrbitQuotientMap J (U ⧸ K)|`
for every `J ≤ S_b` (`elementary_prime_quotient_maps_le_of_normal_dual_capacity`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped IsMulCommutative

namespace Erdos1162

/-- The dual generator bound counts the character tests for every actual
invariant kernel quotient. -/
theorem elementary_prime_quotient_maps_le_of_normal_dual_capacity {U : Type}
    [Group U] [Finite U] (K : Subgroup U) [K.Normal]
    [IsMulCommutative K] (p : ℕ) [Fact p.Prime] (hpow : ∀ k : K, k^p = 1) (t : ℕ)
    (hgen : letI := zmodModule hpow
      SubrepresentationsGeneratedByAtMost (conjRepresentation K p).dual t) :
    ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*p^((b/p)*t)*Nat.card (OrbitQuotientMap J (U ⧸ K)) := by
  let π := QuotientGroup.mk' K
  have hk : π.ker = K := QuotientGroup.ker_mk' K
  let := zmodModule hpow
  let : IsMulCommutative π.ker := by rw [hk]; infer_instance
  let e : π.ker ≃* Multiplicative (Additive K) := MulEquiv.subgroupCongr hk
  have hsep := separates_of_dual_generators p π e (conjRepresentation K p) id
    (fun g x => by rw [conjRepresentation_apply_eq_ofMul]; rfl) hgen
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank (U ⧸ K)
  refine ⟨D,fun b J => ?_⟩
  have hchar (T : OrbitFibre J (U ⧸ K)) := permutation_prime_character_card_le (Fact.out : p.Prime) T.exteriorKernel
  have h := quotient_maps_le_of_exterior_character_bound π (QuotientGroup.mk'_surjective K) J hsep hchar
  simpa only [D,pow_mul] using h

end Erdos1162

/-- info: 'Erdos1162.elementary_prime_quotient_maps_le_of_normal_dual_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.elementary_prime_quotient_maps_le_of_normal_dual_capacity
