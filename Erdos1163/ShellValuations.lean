module

public import Erdos1163.FactorialValuations
public import Erdos1163.ShellCounting
public import Erdos1163.ShellOrderDecomposition
public import Erdos1163.Statement

/-!
# Valuation lists of decomposed orders on a shell

At distinct primes above a positive cutoff `t`, the valuations of `R` sum to at most
`primeWeight R / t` (`sum_shell_factorization_le`). For `M` strictly increasing odd primes above
`t`, a product `m = R * ∏ j, ((d j)! / 2)` with `R > 0`, every `d j ≥ 2`, degree sum at most `B` and
remainder weight at most `B` has valuation list in `shellLists M (B/t)`. A remainder bound on just
the shell containing these primes still gives at most `(choose (M+B/t) (B/t))²` distinct lists
(`card_shell_valuations_le_of_shell_decomposition`).
-/

@[expose] public section

namespace Erdos1163

/-- A common weight budget bounds the remainder weight on every shell. -/
theorem OrderDecomposition.to_shell {B m : ℕ} (h : OrderDecomposition B m) (s : Finset ℕ) :
    ShellOrderDecomposition s B m := by
  obtain ⟨k, R, d, hd, hR, hm, hdeg, hw⟩ := h
  exact ⟨k, R, d, hd, hR, hm, hdeg, (primeRangeWeight_le_primeWeight s R).trans hw⟩

private theorem sum_shell_factorization_le_of_primeRangeWeight {M t : ℕ} (R : ℕ) (p : Fin M → ℕ)
    (hinj : Function.Injective p) (ht : 0 < t) (hcut : ∀ i, t < p i)
    (s : Finset ℕ) (hmem : ∀ i, p i ∈ s) :
    (∑ i, R.factorization (p i)) ≤ primeRangeWeight s R / t := by
  classical
  let weight (q : ℕ) := (q - 1) * R.factorization q
  have hsub : Finset.univ.image p ⊆ s := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hmem i
  apply (Nat.le_div_iff_mul_le ht).mpr
  calc
    (∑ i, R.factorization (p i)) * t = ∑ i, t * R.factorization (p i) := by
      rw [Nat.mul_comm, Finset.mul_sum]
    _ ≤ ∑ i, weight (p i) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hcut i))
    _ = ∑ q ∈ Finset.univ.image p, weight q := (Finset.sum_image hinj.injOn).symm
    _ ≤ primeRangeWeight s R := Finset.sum_le_sum_of_subset hsub

/-- A list of distinct primes above `t` uses at least `t` units of prime
weight for every occurrence in the factorization of the remainder. -/
theorem sum_shell_factorization_le {M t : ℕ} (R : ℕ) (p : Fin M → ℕ)
    (hinj : Function.Injective p) (ht : 0 < t) (hcut : ∀ i, t < p i) :
    (∑ i, R.factorization (p i)) ≤ primeWeight R / t :=
  (sum_shell_factorization_le_of_primeRangeWeight R p hinj ht hcut (Finset.univ.image p)
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans
    (Nat.div_le_div_right (primeRangeWeight_le_primeWeight _ R))

private theorem factorization_mem_shellLists_of_sum_le {M k B t m R : ℕ} (p : Fin M → ℕ)
    (hmono : StrictMono p) (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 2 < p i)
    (ht : 0 < t) (hcut : ∀ i, t < p i) (d : Fin k → ℕ) (hd : ∀ j, 2 ≤ d j)
    (hR : 0 < R) (hm : m = R * ∏ j, ((d j).factorial / 2))
    (hdegrees : ∑ j, d j ≤ B) (hsum : (∑ i, R.factorization (p i)) ≤ B / t) :
    (fun i => m.factorization (p i)) ∈ shellLists M (B / t) := by
  refine mem_shellLists.mpr ⟨factorialShellValuations d p, fun i => R.factorization (p i),
    factorialShellValuations_antitone d p hp hmono.monotone, ?_, hsum, ?_⟩
  · intro i
    exact (factorialShellValuations_le d p hp ht hcut i).trans (Nat.div_le_div_right hdegrees)
  · funext i
    rw [hm, factorization_alternating_product d hd hR (hodd i)]
    exact Nat.add_comm ..

/-- The odd-prime valuations of an order with a factorial decomposition lie
in the shell family obtained from its two integer budgets. -/
theorem factorization_mem_shellLists {M k B t m R : ℕ} (p : Fin M → ℕ)
    (hmono : StrictMono p) (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 2 < p i)
    (ht : 0 < t) (hcut : ∀ i, t < p i) (d : Fin k → ℕ) (hd : ∀ j, 2 ≤ d j)
    (hR : 0 < R) (hm : m = R * ∏ j, ((d j).factorial / 2))
    (hdegrees : ∑ j, d j ≤ B) (hweight : primeWeight R ≤ B) :
    (fun i => m.factorization (p i)) ∈ shellLists M (B / t) :=
  factorization_mem_shellLists_of_sum_le p hmono hp hodd ht hcut d hd hR hm hdegrees
    ((sum_shell_factorization_le R p hmono.injective ht hcut).trans (Nat.div_le_div_right hweight))

/-- Count the distinct valuation lists using only a budget on the prime range
that contains the listed primes. -/
theorem card_shell_valuations_le_of_shell_decomposition {M B t : ℕ} {s : Finset ℕ}
    (orders : Finset ℕ) (p : Fin M → ℕ)
    (hmono : StrictMono p) (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 2 < p i)
    (ht : 0 < t) (hcut : ∀ i, t < p i) (hmem : ∀ i, p i ∈ s)
    (hdecomp : ∀ m ∈ orders, ShellOrderDecomposition s B m) :
    (orders.image fun m i => m.factorization (p i)).card ≤ (M + B / t).choose (B / t) ^ 2 := by
  apply (Finset.card_le_card ?_).trans (card_shellLists_le M (B / t))
  intro v hv
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k, R, d, hd, hR, heq, hdegrees, hweight⟩ := hdecomp m hm
  exact factorization_mem_shellLists_of_sum_le p hmono hp hodd ht hcut d hd hR heq hdegrees
    ((sum_shell_factorization_le_of_primeRangeWeight R p hmono.injective ht hcut s hmem).trans
      (Nat.div_le_div_right hweight))

/-- The number of different shell valuation lists among all orders in a finite
family satisfying the factorial and prime-weight budgets. -/
theorem card_shell_valuations_le {M B t : ℕ} (orders : Finset ℕ) (p : Fin M → ℕ)
    (hmono : StrictMono p) (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 2 < p i)
    (ht : 0 < t) (hcut : ∀ i, t < p i)
    (hdecomp : ∀ m ∈ orders, ∃ k R : ℕ, ∃ d : Fin k → ℕ, (∀ j, 2 ≤ d j) ∧ 0 < R ∧
      m = R * ∏ j, ((d j).factorial / 2) ∧ (∑ j, d j) ≤ B ∧ primeWeight R ≤ B) :
    (orders.image fun m i => m.factorization (p i)).card ≤ (M + B / t).choose (B / t) ^ 2 :=
  card_shell_valuations_le_of_shell_decomposition orders p hmono hp hodd ht hcut
    (fun i => Finset.mem_image_of_mem p (Finset.mem_univ i))
    (fun m hm => OrderDecomposition.to_shell (hdecomp m hm) (Finset.univ.image p))

end Erdos1163
