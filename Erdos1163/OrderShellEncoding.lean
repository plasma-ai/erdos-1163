module

public import Erdos1163.Statement
public import Erdos1163.ShellValuations
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.Coset.Card

/-!
# Encoding subgroup orders by dyadic prime shells

The set `primeShell n j` consists of primes at most `n` in `(2^j, 2^(j+1)]`, and
`orderShellIndices n L` consists of the indices `L ≤ j ≤ n`. For `L ≥ 1`, decompositions of every
attainable order on these shells bound the number of attainable orders by `(n+1)^(2^L+1)` times a
product of squared binomial coefficients
(`card_attainableOrders_le_orderShells_of_shell_decomposition`). A common decomposition budget also
gives this bound (`card_attainableOrders_le_orderShells`).
-/

@[expose] public section

namespace Erdos1163

/-- The primes at most `n` in the interval `(2^j, 2^(j+1)]`. -/
def primeShell (n j : ℕ) : Finset ℕ :=
  (Nat.primesLE n).filter fun p => 2^j < p ∧ p ≤ 2^(j+1)

/-- The dyadic intervals at or above the cutoff `2^L` that may contain primes up to `n`. -/
def orderShellIndices (n L : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (L ≤ ·)

private theorem attainableOrder_pos_dvd {n m : ℕ} (hm : m ∈ attainableOrders n) :
    0 < m ∧ m ∣ n.factorial := by
  obtain ⟨H, rfl⟩ := hm
  refine ⟨Nat.card_pos, ?_⟩
  simpa only [Nat.card_perm, Nat.card_fin] using Subgroup.card_subgroup_dvd_card H

private theorem prime_mem_orderShell {n L p : ℕ} (hp : p.Prime) (hpN : p ≤ n)
    (hpL : 2^L < p) :
    ∃ j ∈ orderShellIndices n L, p ∈ primeShell n j := by
  let j := Nat.log 2 (p - 1)
  have hp2 := hp.two_le
  have hlow : 2^j < p := by
    have h := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
    change 2^j ≤ p - 1 at h
    omega
  have hhigh : p ≤ 2^(j+1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
    change p - 1 < 2^(j+1) at h
    omega
  have hjL : L ≤ j := by
    by_contra! hjL
    have hpow : 2^(j+1) ≤ (2 : ℕ)^L :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge (hhigh.trans hpow)) hpL
  have hjN : j < n+1 := by
    have h := Nat.log_le_self 2 (p - 1)
    change j ≤ p - 1 at h
    omega
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hjL⟩,
    Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN, hp⟩, hlow, hhigh⟩⟩

/-- An order is determined by its small-prime exponents and its lists on
the remaining dyadic intervals. The product of the bounds for these lists
bounds the number of possible encodings. -/
theorem card_attainableOrders_le_orderShells_of_shell_decomposition (n L : ℕ) (B : ℕ → ℕ)
    (hL : 1 ≤ L)
    (hdecomp : ∀ j ∈ orderShellIndices n L, ∀ m ∈ attainableOrders n,
      ShellOrderDecomposition (primeShell n j) (B j) m) :
    (attainableOrders n).ncard ≤ (n+1)^(2^L+1) *
      ∏ j ∈ orderShellIndices n L, ((primeShell n j).card + B j/(2^j)).choose (B j/(2^j)) ^ 2 := by
  classical
  have hfinite : (attainableOrders n).Finite := Set.finite_range _
  let orders := hfinite.toFinset
  have hmem (m : orders) : (m : ℕ) ∈ attainableOrders n :=
    hfinite.mem_toFinset.mp m.property
  have hpos (m : orders) : (m : ℕ) ≠ 0 := (attainableOrder_pos_dvd (hmem m)).1.ne'
  have hle (m : orders) (p : ℕ) : (m : ℕ).factorization p ≤ n.factorial.factorization p :=
    Nat.factorization_le_factorization_of_dvd_right
      (attainableOrder_pos_dvd (hmem m)).2 (hpos m) (Nat.factorial_ne_zero n)
  have hsmall (m : orders) (p : ℕ) : (m : ℕ).factorization p < n+1 := by
    by_cases hp : p.Prime
    · exact Nat.lt_succ_of_le ((hle m p).trans
        ((Nat.factorization_factorial_le_div_pred hp n).trans (Nat.div_le_self _ _)))
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.succ_pos _
  let primes (j : ℕ) : Fin (primeShell n j).card ↪o ℕ := (primeShell n j).orderEmbOfFin rfl
  let lists (j : ℕ) : Finset (Fin (primeShell n j).card → ℕ) :=
    orders.image fun m i => m.factorization (primes j i)
  let encode (m : orders) : (Fin (2^L+1) → Fin (n+1)) ×
      ((j : orderShellIndices n L) → lists j) :=
    ⟨fun p => ⟨(m : ℕ).factorization p, hsmall m p⟩,
      fun j => ⟨fun i => (m : ℕ).factorization (primes j i),
        Finset.mem_image_of_mem _ m.property⟩⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hpos a) (hpos b)
    intro p
    by_cases hp : p.Prime
    · by_cases hpN : p ≤ n
      · by_cases hpL : p ≤ 2^L
        · exact congrArg (fun z => (z.1 ⟨p, Nat.lt_succ_of_le hpL⟩).val) hab
        · obtain ⟨j, hj, hpj⟩ := prime_mem_orderShell hp hpN (lt_of_not_ge hpL)
          obtain ⟨i, hi⟩ : p ∈ Set.range (primes j) := by
            rw [show Set.range (primes j) = ↑(primeShell n j) from
              Finset.range_orderEmbOfFin _ rfl]
            exact Finset.mem_coe.mpr hpj
          have he := congrArg (fun z => (z.2 ⟨j, hj⟩).val i) hab
          change (a : ℕ).factorization (primes j i) = (b : ℕ).factorization (primes j i) at he
          simpa only [hi] using he
      · have hz := Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge hpN)
        rw [Nat.le_zero.mp ((hle a p).trans_eq hz), Nat.le_zero.mp ((hle b p).trans_eq hz)]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have hcount (j : ℕ) (hj : j ∈ orderShellIndices n L) :
      (lists j).card ≤ ((primeShell n j).card + B j/(2^j)).choose (B j/(2^j)) ^ 2 := by
    have hjL : L ≤ j := (Finset.mem_filter.mp hj).2
    have hmin : (2 : ℕ) ≤ 2^j := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (hL.trans hjL)
    have hpr (i : Fin (primeShell n j).card) :
        (primes j i).Prime ∧ 2^j < primes j i := by
      have hi : primes j i ∈ primeShell n j := Finset.orderEmbOfFin_mem _ rfl i
      obtain ⟨hiN, hiL, _⟩ := Finset.mem_filter.mp hi
      exact ⟨(Nat.mem_primesLE.mp hiN).2, hiL⟩
    exact card_shell_valuations_le_of_shell_decomposition orders (primes j) (primes j).strictMono
      (fun i => (hpr i).1) (fun i => hmin.trans_lt (hpr i).2) (pow_pos (by decide) _)
      (fun i => (hpr i).2) (Finset.orderEmbOfFin_mem _ rfl)
      (fun m hm => hdecomp j hj m (hfinite.mem_toFinset.mp hm))
  calc
    (attainableOrders n).ncard = Fintype.card orders := by
      rw [Fintype.card_coe, Set.ncard_eq_toFinset_card _ hfinite]
    _ ≤ Fintype.card ((Fin (2^L+1) → Fin (n+1)) ×
        ((j : orderShellIndices n L) → lists j)) := Fintype.card_le_of_injective encode hinj
    _ = (n+1)^(2^L+1) * ∏ j ∈ orderShellIndices n L, (lists j).card := by
      rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Fintype.card_pi]
      simp only [Fintype.card_coe]
      exact congrArg (fun v : ℕ => (n+1)^(2^L+1) * v)
        (Finset.prod_coe_sort (f := fun j : ℕ => (lists j).card) (s := orderShellIndices n L))
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.prod_le_prod hcount)

/-- A common factorial and prime-weight budget gives the same bound on every
shell in the encoding. -/
theorem card_attainableOrders_le_orderShells (n B L : ℕ) (hL : 1 ≤ L)
    (hdecomp : ∀ m ∈ attainableOrders n, OrderDecomposition B m) :
    (attainableOrders n).ncard ≤ (n+1)^(2^L+1) *
      ∏ j ∈ orderShellIndices n L, ((primeShell n j).card + B/(2^j)).choose (B/(2^j)) ^ 2 :=
  card_attainableOrders_le_orderShells_of_shell_decomposition n L (fun _ => B) hL
    (fun j _ m hm => (hdecomp m hm).to_shell (primeShell n j))

end Erdos1163
