module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Centralizers of fixed-point-free prime-order permutations

A fixed-point-free permutation consisting of `q` cycles, all of prime length `p`, has centralizer
order `p^q * q!` in the full symmetric group (`card_centralizer_of_fixed_free_prime_power`). For
`5 ≤ |Z|` and `q + 2 ≤ |Z| < p`, the order of `Alt(Z)` does not divide this centralizer order
(`not_dvd_card_centralizer_of_fixed_free_prime_power`), ruling out a section isomorphic to `Alt(Z)`.
-/

@[expose] public section

open Equiv

namespace Erdos1163

/-- The centralizer of a permutation with `q` cycles of prime length `p`
and no fixed points has order `p^q * q!`. -/
theorem card_centralizer_of_fixed_free_prime_power {Y : Type*} [Fintype Y] [DecidableEq Y]
    (g : Perm Y) {p q : ℕ} [Fact p.Prime] (hpow : g ^ p = 1)
    (hsupp : g.support = Finset.univ) (hq : Nat.card Y = p * q) :
    Nat.card (Subgroup.centralizer ({g} : Set (Perm Y))) = p ^ q * q.factorial := by
  have htype := Perm.cycleType_of_pow_prime_eq_one hpow
  have hcount : g.cycleType.card = q := by
    have he : g.cycleType.sum = p * q := by
      rw [Perm.sum_cycleType, hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, hq]
    nth_rewrite 1 [htype] at he
    rw [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at he
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : Nat.Prime p).pos he
  rw [Perm.nat_card_centralizer, g.sum_cycleType, hsupp, Finset.card_univ, Nat.sub_self,
    Nat.factorial_zero, one_mul, htype, hcount, Multiset.prod_replicate]
  congr 1
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [Multiset.toFinset_replicate]
    simp [hq0]

/-- A prime-cycle centralizer on the moved points has no alternating section
of a degree between `q + 2` and the prime. -/
theorem not_dvd_card_centralizer_of_fixed_free_prime_power
    {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (g : Perm Y) {p q : ℕ} [Fact p.Prime] (hpow : g ^ p = 1)
    (hsupp : g.support = Finset.univ) (hq : Nat.card Y = p * q)
    (hZ : 5 ≤ Nat.card Z) (hZq : q + 2 ≤ Nat.card Z) (hZp : Nat.card Z < p) :
    ¬ Nat.card (alternatingGroup Z) ∣ Nat.card (Subgroup.centralizer ({g} : Set (Perm Y))) := by
  let f := Nat.card Z
  let m := Nat.card (alternatingGroup Z)
  have hp : p.Prime := Fact.out
  intro hd
  rw [card_centralizer_of_fixed_free_prime_power g hpow hsupp hq] at hd
  let _ : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard : 2 * m = f.factorial :=
    (two_mul_nat_card_alternatingGroup (α := Z)).trans Nat.card_perm
  have hpd : ¬ p ∣ m := by
    intro h
    apply (not_le_of_gt hZp)
    apply hp.dvd_factorial.mp
    rw [← hcard]
    exact dvd_mul_of_dvd_right h _
  have hmq : m ≤ q.factorial :=
    Nat.le_of_dvd q.factorial_pos ((hp.coprime_pow_of_not_dvd hpd).dvd_of_dvd_mul_left hd)
  have hlast : 0 < (f - 1).factorial := Nat.factorial_pos _
  have hq' : q.factorial ≤ (f - 1).factorial :=
    Nat.le_of_dvd hlast (Nat.factorial_dvd_factorial (by omega))
  have hlt : 2 * q.factorial < f.factorial := by
    calc
      _ ≤ 2 * (f - 1).factorial := Nat.mul_le_mul_left _ hq'
      _ < f * (f - 1).factorial := Nat.mul_lt_mul_of_pos_right (by omega) hlast
      _ = _ := by
        conv_rhs => rw [show f = f - 1 + 1 by omega, Nat.factorial_succ]
        congr 1
        omega
  exact hlt.not_ge (hcard ▸ Nat.mul_le_mul_left 2 hmq)

end Erdos1163
