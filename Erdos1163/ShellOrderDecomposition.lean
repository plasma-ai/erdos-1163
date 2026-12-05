module

public import Erdos1163.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Order decompositions restricted to a prime shell

The weight `primeRangeWeight s m` counts only primes in `s`, is at most `primeWeight m`, and is
monotone under divisibility among positive integers. Decompositions `ShellOrderDecomposition s B m`
bound both the sum of factorial degrees and the remainder's weight on `s` by `B`, and admit products
with added budgets (`ShellOrderDecomposition.mul`) and budget enlargement
(`ShellOrderDecomposition.mono`). The order `R * (d! / 2)` has such a decomposition when
`2 ≤ d ≤ B`, `R > 0` and `primeRangeWeight s R ≤ B` (`ShellOrderDecomposition.of_factorial`).
-/

@[expose] public section

namespace Erdos1163

/-- The contribution of the primes in `s` to the prime weight of an order. -/
def primeRangeWeight (s : Finset ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ s, (p - 1) * m.factorization p

/-- A factorial decomposition with the remainder budget imposed on one prime range. -/
def ShellOrderDecomposition (s : Finset ℕ) (B m : ℕ) : Prop :=
  ∃ k R : ℕ, ∃ d : Fin k → ℕ, (∀ j, 2 ≤ d j) ∧ 0 < R ∧
    m = R * ∏ j, ((d j).factorial / 2) ∧ (∑ j, d j) ≤ B ∧ primeRangeWeight s R ≤ B

/-- Restricting the prime weight to a finite range can only decrease it. -/
theorem primeRangeWeight_le_primeWeight (s : Finset ℕ) (m : ℕ) :
    primeRangeWeight s m ≤ primeWeight m := by
  classical
  unfold primeRangeWeight primeWeight
  refine (Finset.sum_le_sum_of_subset (t := s ∪ m.primeFactors) Finset.subset_union_left).trans_eq ?_
  symm
  apply Finset.sum_subset Finset.subset_union_right
  intro p _ hp
  rw [Finsupp.notMem_support_iff.mp hp, Nat.mul_zero]

private theorem primeRangeWeight_mul (s : Finset ℕ) {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    primeRangeWeight s (u * v) = primeRangeWeight s u + primeRangeWeight s v := by
  simp only [primeRangeWeight, Nat.factorization_mul hu hv, Finsupp.add_apply,
    Nat.mul_add, Finset.sum_add_distrib]

/-- An order divisor uses at most the same budget on any prime range. -/
theorem primeRangeWeight_le_of_dvd (s : Finset ℕ) {u v : ℕ} (hv : v ≠ 0) (h : u ∣ v) :
    primeRangeWeight s u ≤ primeRangeWeight s v := by
  obtain ⟨k, rfl⟩ := h
  rw [primeRangeWeight_mul s (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv)]
  exact Nat.le_add_right _ _

namespace ShellOrderDecomposition

theorem of_primeRangeWeight_le {s : Finset ℕ} {B m : ℕ} (hm : 0 < m)
    (hweight : primeRangeWeight s m ≤ B) : ShellOrderDecomposition s B m := by
  refine ⟨0, m, Fin.elim0, fun j => j.elim0, hm, by simp, by simp, hweight⟩

theorem one (s : Finset ℕ) (B : ℕ) : ShellOrderDecomposition s B 1 :=
  of_primeRangeWeight_le Nat.one_pos (by simp [primeRangeWeight])

theorem of_factorial {s : Finset ℕ} {B d R : ℕ} (hd : 2 ≤ d) (hB : d ≤ B)
    (hR : 0 < R) (hw : primeRangeWeight s R ≤ B) : ShellOrderDecomposition s B
      (R * (d.factorial / 2)) := by
  exact ⟨1, R, fun _ => d, fun _ => hd, hR,
    by rw [Fin.prod_univ_one], by simpa only [Fin.sum_univ_one] using hB, hw⟩

theorem mono {s : Finset ℕ} {B C m : ℕ} (h : ShellOrderDecomposition s B m) (hBC : B ≤ C) :
    ShellOrderDecomposition s C m := by
  obtain ⟨k, R, d, hd, hR, hm, hsum, hweight⟩ := h
  exact ⟨k, R, d, hd, hR, hm, hsum.trans hBC, hweight.trans hBC⟩

theorem mul {s : Finset ℕ} {B C m n : ℕ} (hm : ShellOrderDecomposition s B m)
    (hn : ShellOrderDecomposition s C n) : ShellOrderDecomposition s (B + C) (m * n) := by
  obtain ⟨k, R, d, hd, hR, hm, hdeg, hw⟩ := hm
  obtain ⟨l, S, e, he, hS, hn, heg, hv⟩ := hn
  refine ⟨k + l, R * S, Fin.append d e, ?_, Nat.mul_pos hR hS, ?_, ?_, ?_⟩
  · apply Fin.addCases
    · intro i
      simpa using hd i
    · intro i
      simpa using he i
  · rw [hm, hn, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ac_rfl
  · rw [Fin.sum_univ_add]
    simpa only [Fin.append_left, Fin.append_right] using Nat.add_le_add hdeg heg
  · rw [primeRangeWeight_mul s hR.ne' hS.ne']
    exact Nat.add_le_add hw hv

end ShellOrderDecomposition

end Erdos1163
