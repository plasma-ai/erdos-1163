module

public import Erdos1163.OrderShellEncoding
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Set.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.Coset.Card

/-!
# Shell encoding with separate factorial and remainder budgets

The predicate `SplitShellOrderDecomposition s A B m` bounds factorial degrees in total by `A` and
remainder weight on `s` by `B`. The list count
`|splitShellLists M K L| ≤ choose (M+K) K * choose (M+L) L` gives a bound on attainable orders when
every order admits the required split decompositions on shells starting at an index of at least one
(`card_attainableOrders_le_of_split_shell_decomposition`). For `j ≥ 1`, `primeShell n j` has at most
`2^(j+1) / j` primes (`card_primeShell_mul_le`).
-/

@[expose] public section

namespace Erdos1163

/-- A factorial decomposition with one budget for the factorial degrees and a
separate budget for the remainder weight on one prime range. -/
def SplitShellOrderDecomposition (s : Finset ℕ) (A B m : ℕ) : Prop :=
  ∃ k R : ℕ, ∃ d : Fin k → ℕ, (∀ j, 2 ≤ d j) ∧ 0 < R ∧
    m = R * ∏ j, ((d j).factorial / 2) ∧ (∑ j, d j) ≤ A ∧ primeRangeWeight s R ≤ B

private theorem primeRangeWeight_mul (s : Finset ℕ) {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    primeRangeWeight s (u * v) = primeRangeWeight s u + primeRangeWeight s v := by
  simp only [primeRangeWeight, Nat.factorization_mul hu hv, Finsupp.add_apply,
    Nat.mul_add, Finset.sum_add_distrib]

namespace SplitShellOrderDecomposition

theorem of_primeRangeWeight_le {s : Finset ℕ} {A B m : ℕ} (hm : 0 < m)
    (hweight : primeRangeWeight s m ≤ B) : SplitShellOrderDecomposition s A B m := by
  refine ⟨0, m, Fin.elim0, fun j => j.elim0, hm, by simp, by simp, hweight⟩

theorem one (s : Finset ℕ) (A B : ℕ) : SplitShellOrderDecomposition s A B 1 :=
  of_primeRangeWeight_le Nat.one_pos (by simp [primeRangeWeight])

theorem of_factorial {s : Finset ℕ} {A B d R : ℕ} (hd : 2 ≤ d) (hA : d ≤ A)
    (hR : 0 < R) (hw : primeRangeWeight s R ≤ B) :
    SplitShellOrderDecomposition s A B (R * (d.factorial / 2)) := by
  exact ⟨1, R, fun _ => d, fun _ => hd, hR,
    by rw [Fin.prod_univ_one], by simpa only [Fin.sum_univ_one] using hA, hw⟩

theorem mono {s : Finset ℕ} {A B C D m : ℕ} (h : SplitShellOrderDecomposition s A B m)
    (hAC : A ≤ C) (hBD : B ≤ D) : SplitShellOrderDecomposition s C D m := by
  obtain ⟨k, R, d, hd, hR, hm, hsum, hweight⟩ := h
  exact ⟨k, R, d, hd, hR, hm, hsum.trans hAC, hweight.trans hBD⟩

theorem mul {s : Finset ℕ} {A B C D m n : ℕ} (hm : SplitShellOrderDecomposition s A B m)
    (hn : SplitShellOrderDecomposition s C D n) :
    SplitShellOrderDecomposition s (A + C) (B + D) (m * n) := by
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

/-- A decomposition with one common budget has the same budget on both parts. -/
theorem of_shell {s : Finset ℕ} {B m : ℕ} (h : ShellOrderDecomposition s B m) :
    SplitShellOrderDecomposition s B B m :=
  h

end SplitShellOrderDecomposition

/-- Candidate prime-exponent lists in a shell, with a decreasing factorial part
bounded by `K` and a remainder of total multiplicity at most `L`. -/
noncomputable def splitShellLists (M K L : ℕ) : Finset (Fin M → ℕ) := by
  classical
  exact ((monotoneLists M K) ×ˢ (residualLists M L)).image fun x => x.1 + x.2

theorem mem_splitShellLists_of_parts {M K L : ℕ} {u e : Fin M → ℕ} (hmono : Antitone u)
    (hbound : ∀ i, u i ≤ K) (hsum : (∑ i, e i) ≤ L) : u + e ∈ splitShellLists M K L := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨(u, e), Finset.mem_product.mpr
    ⟨mem_monotoneLists.mpr ⟨hmono, hbound⟩, mem_residualLists.mpr hsum⟩, rfl⟩

/-- There are at most `choose (M + K) K * choose (M + L) L` split exponent lists. -/
theorem card_splitShellLists_le (M K L : ℕ) :
    (splitShellLists M K L).card ≤ (M + K).choose K * (M + L).choose L := by
  classical
  calc
    (splitShellLists M K L).card ≤ ((monotoneLists M K) ×ˢ (residualLists M L)).card :=
      Finset.card_image_le
    _ = (monotoneLists M K).card * (residualLists M L).card := Finset.card_product ..
    _ ≤ _ := Nat.mul_le_mul (card_monotoneLists_le M K) (card_residualLists_le M L)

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

/-- Count the distinct valuation lists on one shell using separate budgets for
the factorial degrees and the remainder weight. -/
theorem card_shell_valuations_le_of_split_shell_decomposition {M A B t : ℕ} {s : Finset ℕ}
    (orders : Finset ℕ) (p : Fin M → ℕ)
    (hmono : StrictMono p) (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 2 < p i)
    (ht : 0 < t) (hcut : ∀ i, t < p i) (hmem : ∀ i, p i ∈ s)
    (hdecomp : ∀ m ∈ orders, SplitShellOrderDecomposition s A B m) :
    (orders.image fun m i => m.factorization (p i)).card ≤
      (M + A / t).choose (A / t) * (M + B / t).choose (B / t) := by
  apply (Finset.card_le_card ?_).trans (card_splitShellLists_le M (A / t) (B / t))
  intro v hv
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k, R, d, hd, hR, heq, hdegrees, hweight⟩ := hdecomp m hm
  have hval : (fun i => m.factorization (p i)) =
      factorialShellValuations d p + fun i => R.factorization (p i) := by
    funext i
    rw [heq, factorization_alternating_product d hd hR (hodd i)]
    exact Nat.add_comm ..
  rw [hval]
  exact mem_splitShellLists_of_parts (factorialShellValuations_antitone d p hp hmono.monotone)
    (fun i => (factorialShellValuations_le d p hp ht hcut i).trans (Nat.div_le_div_right hdegrees))
    ((sum_shell_factorization_le_of_primeRangeWeight R p hmono.injective ht hcut s hmem).trans
      (Nat.div_le_div_right hweight))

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

/-- An order is determined by its small-prime exponents and its lists on the
remaining dyadic intervals. With separate factorial and remainder budgets on
each interval, the product of the two list counts bounds the encodings. -/
theorem card_attainableOrders_le_of_split_shell_decomposition (n L : ℕ) (A B : ℕ → ℕ)
    (hL : 1 ≤ L)
    (hdecomp : ∀ j ∈ orderShellIndices n L, ∀ m ∈ attainableOrders n,
      SplitShellOrderDecomposition (primeShell n j) (A j) (B j) m) :
    (attainableOrders n).ncard ≤ (n+1)^(2^L+1) *
      ∏ j ∈ orderShellIndices n L, ((primeShell n j).card + A j/(2^j)).choose (A j/(2^j)) *
        ((primeShell n j).card + B j/(2^j)).choose (B j/(2^j)) := by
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
      (lists j).card ≤ ((primeShell n j).card + A j/(2^j)).choose (A j/(2^j)) *
        ((primeShell n j).card + B j/(2^j)).choose (B j/(2^j)) := by
    have hjL : L ≤ j := (Finset.mem_filter.mp hj).2
    have hmin : (2 : ℕ) ≤ 2^j := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (hL.trans hjL)
    have hpr (i : Fin (primeShell n j).card) :
        (primes j i).Prime ∧ 2^j < primes j i := by
      have hi : primes j i ∈ primeShell n j := Finset.orderEmbOfFin_mem _ rfl i
      obtain ⟨hiN, hiL, _⟩ := Finset.mem_filter.mp hi
      exact ⟨(Nat.mem_primesLE.mp hiN).2, hiL⟩
    exact card_shell_valuations_le_of_split_shell_decomposition orders (primes j)
      (primes j).strictMono (fun i => (hpr i).1) (fun i => hmin.trans_lt (hpr i).2)
      (pow_pos (by decide) _) (fun i => (hpr i).2) (Finset.orderEmbOfFin_mem _ rfl)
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

/-- The primes in `(2 ^ j, 2 ^ (j + 1)]` divide the central binomial coefficient
`choose (2 ^ (j + 1)) (2 ^ j)`, so there are at most `2 ^ (j + 1) / j` of them. -/
theorem card_primeShell_mul_le (n j : ℕ) : (primeShell n j).card * j ≤ 2 ^ (j + 1) := by
  let x := 2 ^ j
  have hmem (p : ℕ) (hp : p ∈ primeShell n j) : p.Prime ∧ x < p ∧ p ≤ x + x := by
    obtain ⟨hpN, hlo, hhi⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hpN).2, hlo, by simpa only [x, pow_succ, Nat.mul_two] using hhi⟩
  have hdvd : (∏ p ∈ primeShell n j, p) ∣ (x + x).choose x :=
    Finset.prod_primes_dvd _ (fun p hp => (hmem p hp).1.prime)
      (fun p hp => (hmem p hp).1.dvd_choose_add (hmem p hp).2.1 (hmem p hp).2.1 (hmem p hp).2.2)
  have hprod : x ^ (primeShell n j).card ≤ ∏ p ∈ primeShell n j, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (hmem p hp).2.1.le
  have hchoose : (x + x).choose x ≤ 2 ^ (2 ^ (j + 1)) := by
    simpa only [x, pow_succ, Nat.mul_two] using Nat.choose_le_two_pow (x + x) x
  have hpow : 2 ^ (j * (primeShell n j).card) ≤ 2 ^ (2 ^ (j + 1)) := by
    rw [pow_mul]
    exact hprod.trans ((Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_left x x)) hdvd).trans hchoose)
  rw [Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (by decide)).mp hpow

end Erdos1163
