module

public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Orbits of a Sylow subgroup on a transitive set

Let `G` act transitively on `Ω` and let `P` be a Sylow `p`-subgroup of `G`. If
`p ^ k` divides `|Ω|`, then it divides the size of every `P`-orbit, so `P` has at
most `|Ω| / p ^ k` orbits.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

variable {G : Type*} {Ω : Type*} [Group G] [Finite G] [Finite Ω]
  [MulAction G Ω] [MulAction.IsPretransitive G Ω] {p k : ℕ} [Fact p.Prime]

omit [Finite Ω] in
/-- If `p ^ k` divides the size of a transitive set, it divides the size of every
orbit of a Sylow `p`-subgroup. -/
theorem prime_pow_dvd_card_orbit_of_sylow (P : Sylow p G)
    (hdvd : p ^ k ∣ Nat.card Ω) (x : Ω) :
    p ^ k ∣ Nat.card (MulAction.orbit P x) := by
  set S := MulAction.stabilizer G x
  -- the `P`-orbit of `x` has size `[P : P ⊓ S]`
  have horbit : Nat.card (MulAction.orbit P x) = S.relIndex P := by
    rw [Subgroup.relIndex, MulAction.stabilizer_subgroupOf, MulAction.index_stabilizer,
      Nat.card_coe_set_eq]
  -- `[G : S] = |Ω|` divides `[G : P ⊓ S] = [P : P ⊓ S] * [G : P]`
  have hsplit : Nat.card Ω ∣ S.relIndex P * (P : Subgroup G).index :=
    calc Nat.card Ω = S.index := (MulAction.index_stabilizer_of_transitive G x).symm
      _ ∣ (S ⊓ P).index := Subgroup.index_dvd_of_le inf_le_left
      _ = (S ⊓ P).relIndex P * (P : Subgroup G).index :=
          (Subgroup.relIndex_mul_index inf_le_right).symm
      _ = S.relIndex P * (P : Subgroup G).index := by rw [Subgroup.inf_relIndex_right]
  have hcoprime : (p ^ k).Coprime (P : Subgroup G).index :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr P.not_dvd_index)
  rw [horbit]
  exact hcoprime.dvd_of_dvd_mul_right (hdvd.trans hsplit)

/-- Every orbit of a Sylow `p`-subgroup on a transitive set has at least `p ^ k`
points when `p ^ k` divides the size of the set. -/
theorem prime_pow_le_card_orbit_of_sylow (P : Sylow p G)
    (hdvd : p ^ k ∣ Nat.card Ω) (x : Ω) :
    p ^ k ≤ Nat.card (MulAction.orbit P x) := by
  have : Nonempty (MulAction.orbit P x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
  exact Nat.le_of_dvd Nat.card_pos (prime_pow_dvd_card_orbit_of_sylow P hdvd x)

/-- A Sylow `p`-subgroup has at most `|Ω| / p ^ k` orbits on a transitive set `Ω`
whose size is divisible by `p ^ k`. -/
theorem card_orbitRel_quotient_le_div_of_sylow (P : Sylow p G)
    (hdvd : p ^ k ∣ Nat.card Ω) :
    Nat.card (MulAction.orbitRel.Quotient P Ω) ≤ Nat.card Ω / p ^ k := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient P Ω)
  rw [Nat.le_div_iff_mul_le (pow_pos (Fact.out : p.Prime).pos k)]
  calc Nat.card (MulAction.orbitRel.Quotient P Ω) * p ^ k
      = ∑ _ω : MulAction.orbitRel.Quotient P Ω, p ^ k := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ∑ ω : MulAction.orbitRel.Quotient P Ω, Nat.card (MulAction.orbit P ω.out) :=
        Finset.sum_le_sum fun ω _ => prime_pow_le_card_orbit_of_sylow P hdvd ω.out
    _ = Nat.card (Σ ω : MulAction.orbitRel.Quotient P Ω, MulAction.orbit P ω.out) :=
        Nat.card_sigma.symm
    _ = Nat.card Ω := Nat.card_congr (MulAction.selfEquivSigmaOrbits P Ω).symm

end Erdos1162
