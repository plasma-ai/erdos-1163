module

public import Erdos1162.BenchmarkDecay
public import Erdos1162.LowRankUpperBound
public import Erdos1162.PGroupSubgroupCount
import Erdos1162.PrimeSubgroupBudget
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.SetLike.Fintype

/-!
# Subgroups of prime-power order for primes at least five

Defines `largePrimeSubgroupCount n`, counting each subgroup of `S_n` of prime-power order for some
prime at least five once, including the trivial subgroup. For `n ≥ 5`,
`largePrimeSubgroupCount_le_sylow_bound` bounds the count by `(n+1)·n!·(m+1)·p^{⌊(m+1)²/4⌋}` for
some `p ≥ 5`, where `m = ⌊n/(p-1)⌋`. The count times `2^n` is eventually at most the number of
labelled configurations, and its ratio to `subgroupCountBenchmark n` tends to zero.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- The group has prime-power order for a prime at least five. -/
def IsLargePrimeSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ IsPGroup p H

/-- The number of subgroups of the symmetric group whose order is a power of some
prime at least five. Each subgroup is counted once, including the trivial subgroup. -/
noncomputable def largePrimeSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsLargePrimeSubgroup H}

/-- The primes up to the degree cover the whole family. The prime five
accounts for the trivial subgroup in every degree from five onwards. -/
private theorem largePrimeSubgroupCount_le_max (n : ℕ) (hn : 5 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ≤ n ∧
      largePrimeSubgroupCount n ≤ (n+1) * Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsPGroup p H} := by
  classical
  let I := {p : Fin (n+1) // p.val.Prime ∧ 5 ≤ p.val}
  let G := Equiv.Perm (Fin n)
  let F (p : I) := {H : Subgroup G // IsPGroup p.1.val H}
  let A := {H : Subgroup G // ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ IsPGroup p H}
  let : Nonempty I := ⟨⟨⟨5, by omega⟩, (by decide : Nat.Prime 5), le_rfl⟩⟩
  let f (x : (p : I) × F p) : A := ⟨x.2.1, x.1.1.val, x.1.2.1, x.1.2.2, x.2.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨H, p, hp, hlarge, hP⟩
    by_cases h : H = ⊥
    · subst H
      exact ⟨⟨⟨⟨5, by omega⟩, (by decide : Nat.Prime 5), le_rfl⟩, ⟨⊥, IsPGroup.of_bot⟩⟩, rfl⟩
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, ha⟩ := hP.exists_card_eq
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact h (H.eq_bot_iff_card.mpr (by simpa using ha))
      have hdiv : p ∣ n.factorial := by
        have hG := H.card_subgroup_dvd_card
        rw [show Nat.card G = n.factorial by simp only [G, Nat.card_perm, Nat.card_fin], ha] at hG
        exact (dvd_pow_self p ha0).trans hG
      have hle := hp.dvd_factorial.mp hdiv
      exact ⟨⟨⟨⟨p, by omega⟩, hp, hlarge⟩, ⟨H, hP⟩⟩, rfl⟩
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : I => Nat.card (F p))
  refine ⟨p.1.val, p.2.1, p.2.2, by have := p.1.isLt; omega, ?_⟩
  calc
    _ ≤ Nat.card ((q : I) × F q) := Nat.card_le_card_of_surjective f hsurj
    _ = ∑ q : I, Nat.card (F q) := Nat.card_sigma
    _ ≤ ∑ _q : I, Nat.card (F p) := Finset.sum_le_sum (fun q _ => hp q)
    _ = Nat.card I * Nat.card (F p) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa [I] using
      (Finite.card_subtype_le (fun p : Fin (n+1) => p.val.Prime ∧ 5 ≤ p.val)))

/-- Sylow's theorem and the factorial valuation bound the number of subgroups
for a fixed prime before summing over the possible primes. -/
private theorem primeSubgroupCount_le_factorial (n p : ℕ) (hp : p.Prime) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsPGroup p H} ≤
      n.factorial * ((n / (p - 1) + 1) * p ^ ((n / (p - 1) + 1) ^ 2 / 4)) := by
  let : Fact p.Prime := ⟨hp⟩
  have horder (P : Sylow p (Equiv.Perm (Fin n))) : Nat.card P ≤ p ^ (n / (p - 1)) := by
    rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    exact Nat.pow_le_pow_right hp.pos (Nat.factorization_factorial_le_div_pred hp n)
  simpa only [Nat.card_perm, Nat.card_fin] using primeSubgroupCount_quadratic_le p _ horder

/-- A single prime maximizing the subgroup count bounds the union over all large primes. -/
theorem largePrimeSubgroupCount_le_sylow_bound (n : ℕ) (hn : 5 ≤ n) :
    ∃ p : ℕ, 5 ≤ p ∧ largePrimeSubgroupCount n ≤
      (n+1) * (n.factorial * ((n/(p-1) + 1) * p ^ ((n/(p-1) + 1)^2 / 4))) := by
  obtain ⟨p, hp, hlarge, _, hcount⟩ := largePrimeSubgroupCount_le_max n hn
  exact ⟨p, hlarge, hcount.trans (Nat.mul_le_mul_left _ (primeSubgroupCount_le_factorial n p hp))⟩

/-- The joint contribution of every prime at least five is exponentially
small compared with the number of labelled configurations. -/
theorem largePrimeSubgroupCount_mul_pow_le :
    ∀ᶠ n : ℕ in atTop, largePrimeSubgroupCount n * 2 ^ n ≤
      Nat.card (LabelledConfiguration (n/2) (decide (n%2 = 1))) := by
  filter_upwards [eventually_ge_atTop 5, eventually_primeSubgroup_dimension_budget] with n hn hbudget
  obtain ⟨p, hlarge, hcount⟩ := largePrimeSubgroupCount_le_sylow_bound n hn
  calc
    _ ≤ ((n+1) * (n.factorial * ((n/(p-1) + 1) * p ^ ((n/(p-1) + 1)^2 / 4)))) * 2^n :=
      Nat.mul_le_mul_right _ hcount
    _ ≤ 2 ^ ((n/4)^2) := by simpa only [Nat.mul_assoc] using hbudget p hlarge
    _ ≤ _ := by simpa only [Nat.div_div_eq_div_mul] using
                  pow_le_configuration_card (n/2) (decide (n%2 = 1))

/-- Across all degrees, the subgroups with prime-power order for primes at least
five have zero proportion relative to Sarid's exact benchmark. -/
theorem largePrimeSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (largePrimeSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  exact subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le largePrimeSubgroupCount_mul_pow_le

end Erdos1162
