module

public import Erdos1163.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Arithmetic of prime weight and order decompositions

On positive integers, `primeWeight` is additive on products, satisfies
`primeWeight (m^r) = r * primeWeight m`, and is monotone under divisibility (`primeWeight_mul`,
`primeWeight_le_of_dvd`). For every natural `m`, `primeWeight m ≤ m - 1`. A positive order of prime
weight at most its budget is its own remainder in `OrderDecomposition`, the trivial order fits every
budget, budgets can be enlarged, and products add budgets (`OrderDecomposition.mul`,
`orderDecomposition_finset_prod`).
-/

@[expose] public section

namespace Erdos1163

@[simp]
theorem primeWeight_one : primeWeight 1 = 0 := by
  simp [primeWeight]

@[simp]
theorem primeWeight_two : primeWeight 2 = 1 := by
  change (2 : ℕ).factorization.sum (fun p a => (p - 1) * a) = 1
  simp [Nat.prime_two.factorization]

/-- Prime weight is additive on products of positive integers. -/
theorem primeWeight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeWeight (a * b) = primeWeight a + primeWeight b := by
  change (a * b).factorization.sum (fun p v => (p - 1) * v) =
    a.factorization.sum (fun p v => (p - 1) * v) +
      b.factorization.sum (fun p v => (p - 1) * v)
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index']
  · intro p
    exact Nat.mul_zero _
  · intro p v w
    exact Nat.mul_add _ _ _

/-- The prime weight of a positive power counts the contribution of each copy. -/
theorem primeWeight_pow {m : ℕ} (hm : m ≠ 0) (r : ℕ) :
    primeWeight (m ^ r) = r * primeWeight m := by
  induction r with
  | zero => rw [pow_zero, primeWeight_one, zero_mul]
  | succ r ih => rw [pow_succ, primeWeight_mul (pow_ne_zero _ hm) hm, ih, Nat.succ_mul]

/-- The prime weight is bounded by the integer minus one. -/
theorem primeWeight_le_sub_one (m : ℕ) : primeWeight m ≤ m - 1 := by
  refine Nat.prime_composite_induction (motive := fun n => primeWeight n ≤ n - 1) ?_ ?_ ?_ ?_ m
  · simp [primeWeight]
  · simp
  · intro p hp
    change p.factorization.sum (fun q a => (q - 1) * a) ≤ p - 1
    simp [hp.factorization]
  · intro a ha iha b hb ihb
    rw [primeWeight_mul (by omega : a ≠ 0) (by omega : b ≠ 0)]
    have hsum : a + b ≤ a * b := Nat.add_le_mul ha hb
    omega

/-- Dividing a nonzero integer can only decrease its prime weight. -/
theorem primeWeight_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    primeWeight m ≤ primeWeight n := by
  obtain ⟨k, rfl⟩ := h
  rw [primeWeight_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _

namespace OrderDecomposition

/-- An order within the prime-weight budget can be taken as the remainder. -/
theorem of_primeWeight_le {B m : ℕ} (hm : 0 < m) (hw : primeWeight m ≤ B) :
    OrderDecomposition B m := by
  refine ⟨0, m, Fin.elim0, ?_, hm, ?_, ?_, hw⟩
  · intro j
    exact j.elim0
  · simp
  · simp

/-- The trivial order fits every budget. -/
theorem one (B : ℕ) : OrderDecomposition B 1 :=
  of_primeWeight_le Nat.one_pos (by simp)

/-- Enlarging a budget preserves an order decomposition. -/
theorem mono {B C m : ℕ} (h : OrderDecomposition B m) (hBC : B ≤ C) :
    OrderDecomposition C m := by
  obtain ⟨k, r, d, hd, hr, hm, hsum, hw⟩ := h
  exact ⟨k, r, d, hd, hr, hm, hsum.trans hBC, hw.trans hBC⟩

/-- Multiplying orders concatenates the factorial degrees and adds the budgets. -/
theorem mul {B₁ B₂ m₁ m₂ : ℕ} (h₁ : OrderDecomposition B₁ m₁) (h₂ : OrderDecomposition B₂ m₂) :
    OrderDecomposition (B₁ + B₂) (m₁ * m₂) := by
  obtain ⟨k₁, r₁, d₁, hd₁, hr₁, hm₁, hsum₁, hw₁⟩ := h₁
  obtain ⟨k₂, r₂, d₂, hd₂, hr₂, hm₂, hsum₂, hw₂⟩ := h₂
  refine ⟨k₁ + k₂, r₁ * r₂, Fin.append d₁ d₂, ?_, Nat.mul_pos hr₁ hr₂, ?_, ?_, ?_⟩
  · apply Fin.addCases
    · intro i
      simpa using hd₁ i
    · intro i
      simpa using hd₂ i
  · rw [hm₁, hm₂, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ac_rfl
  · rw [Fin.sum_univ_add]
    simpa only [Fin.append_left, Fin.append_right] using Nat.add_le_add hsum₁ hsum₂
  · rw [primeWeight_mul hr₁.ne' hr₂.ne']
    exact Nat.add_le_add hw₁ hw₂

end OrderDecomposition

/-- A finite product of decomposed orders has the sum of the factor budgets. -/
theorem orderDecomposition_finset_prod {ι : Type*} (s : Finset ι) (B m : ι → ℕ)
    (h : ∀ j ∈ s, OrderDecomposition (B j) (m j)) :
    OrderDecomposition (∑ j ∈ s, B j) (∏ j ∈ s, m j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Finset.prod_empty] using OrderDecomposition.one 0
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Erdos1163
