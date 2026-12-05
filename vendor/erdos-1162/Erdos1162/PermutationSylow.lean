module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Pow

/-!
# Sylow subgroups of the symmetric group

Every Sylow subgroup of `S_n` has order at most `2^n` (`card_permutation_sylow_le_two_pow`), and for
each prime `p` there are at most `n!` Sylow `p`-subgroups (`card_permutation_sylows_le_factorial`).
A transitive permutation `p`-group of degree `n ≥ 2` has `p = n.minFac`
(`prime_eq_minFac_of_transitive_pgroup`).
-/

public section

namespace Erdos1162

/-- The order of every Sylow subgroup of the symmetric group on `n` letters is at most `2^n`. -/
theorem card_permutation_sylow_le_two_pow (n p : ℕ) [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin n))) : Nat.card P ≤ 2 ^ n := by
  rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
  have hp' := hp.out.two_le
  have hbase : p ≤ 2 ^ (p - 1) := by
    have : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
    omega
  have hexp := Nat.factorization_factorial_le_div_pred hp.out n
  calc
    _ ≤ (2 ^ (p - 1)) ^ (n.factorial.factorization p) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (n.factorial.factorization p * (p - 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le (by omega)).mp hexp)

/-- The number of conjugates of a Sylow subgroup is at most the number of permutations. -/
theorem card_permutation_sylows_le_factorial (n p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p (Equiv.Perm (Fin n))) ≤ n.factorial := by
  let P : Sylow p (Equiv.Perm (Fin n)) := Classical.choice inferInstance
  have h := (Subgroup.normalizer (P : Set (Equiv.Perm (Fin n)))).card_quotient_dvd_card
  rw [Nat.card_perm, Nat.card_fin, ← P.card_eq_card_quotient_normalizer] at h
  exact Nat.le_of_dvd n.factorial_pos h

/-- For a transitive permutation `p`-group of degree at least two, the degree determines `p`. -/
theorem prime_eq_minFac_of_transitive_pgroup {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (H : Subgroup (Equiv.Perm (Fin n))) (htrans : MulAction.IsPretransitive H (Fin n))
    (hgroup : IsPGroup p H) : p = n.minFac := by
  have : Fact p.Prime := ⟨hp⟩
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨k, hk⟩ := hgroup.card_orbit x
  rw [MulAction.orbit_eq_univ, Nat.card_univ, Nat.card_fin] at hk
  have hkpos : k ≠ 0 := by rintro rfl; simp at hk; omega
  rw [hk, hp.pow_minFac hkpos]

end Erdos1162
