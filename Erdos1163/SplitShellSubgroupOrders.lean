module

public import Erdos1163.ShellSubgroupOrders
public import Erdos1163.SplitShellEncoding
import Erdos1163.LargePrimeFixedPointInduction
import Erdos1163.PrimitiveOrderFactors
import Erdos1163.SubgroupOrderDecomposition
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Split shell decompositions of subgroup orders

Raising the cutoff preserves `LargePrimeFixedPointBoundAt` (`LargePrimeFixedPointBoundAt.mono`).
Assuming `LargePrimeFixedPointBoundAt F R` with `4 ≤ F ≤ R ^ 2`, every attainable order has, on each
shell with `R ^ 2 n < (2 ^ j) ^ 2`, a split decomposition with degree budget `n + n / R ^ 2` and
remainder budget `2 (F + 1)` times that (`split_shell_order_decomposition_of_fixed_points_at`).
Unconditionally, for every `T` some cutoff `R ≥ T` has common decompositions on all shells and split
ones with remainder coefficient `44` above `R √n` (`exists_split_shell_order_decompositions`).
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

universe u

/-- Raising the cutoff keeps the restricted fixed-point estimate. -/
theorem LargePrimeFixedPointBoundAt.mono {F R S : ℕ} (hRS : R ≤ S)
    (hfixed : LargePrimeFixedPointBoundAt.{u} F R) : LargePrimeFixedPointBoundAt.{u} F S := by
  intro X _ _ G hG hAlt p hp hd hhalf g hg
  exact hfixed hG hAlt hp ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hRS 2)).trans_lt hd)
    hhalf g hg

/-- A divisor of `d!` has no weight on primes above `d`. -/
private theorem primeRangeWeight_eq_zero_of_dvd_factorial {s : Finset ℕ} {d m : ℕ}
    (hprime : ∀ p ∈ s, p.Prime ∧ d < p) (hm : m ∣ d.factorial) :
    primeRangeWeight s m = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have hnd : ¬ p ∣ m := fun h =>
    (Nat.lt_irrefl d) ((((hprime p hp).1.dvd_factorial).mp (h.trans hm)).trans_lt' (hprime p hp).2)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.mul_zero]

/-- Above the cutoff, every attainable order has a split decomposition on the
shell. The factorial degrees use the budget `n + n / R ^ 2` and the remainder
weight uses `2 * (F + 1)` times that budget. Primitive factors of degree at most
`2 ^ j` have no weight on the shell. Larger factors have degree above `R ^ 2`,
so their degree exceeds their share `d - 1` of the budget by at most a factor
`1 + 1 / R ^ 2`. -/
theorem split_shell_order_decomposition_of_fixed_points_at {F R : ℕ} (hF : 4 ≤ F)
    (hFR : F ≤ R ^ 2) (hfixed : LargePrimeFixedPointBoundAt.{0} F R) {n j : ℕ}
    (hj : R ^ 2 * n < (2 ^ j) ^ 2) {m : ℕ} (hm : m ∈ attainableOrders n) :
    SplitShellOrderDecomposition (primeShell n j) (n + n / R ^ 2)
      ((2 * (F + 1)) * (n + n / R ^ 2)) m := by
  classical
  let s := primeShell n j
  let x := (2 : ℕ) ^ j
  let T := R ^ 2
  let c := 2 * (F + 1)
  have hT : 4 ≤ T := hF.trans hFR
  have hpr (p : ℕ) (hp : p ∈ s) : p.Prime ∧ x < p ∧ p ≤ 2 * x := by
    obtain ⟨hpN, hlo, hhi⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hpN).2, hlo,
      by simpa only [x, pow_succ, Nat.mul_comm] using hhi⟩
  have hbudget {b b' : ℕ} (hbb : b ≤ b') : b + b / T ≤ b' + b' / T :=
    Nat.add_le_add hbb (Nat.div_le_div_right hbb)
  have hadd (b b' : ℕ) : (b + b / T) + (b' + b' / T) ≤ (b + b') + (b + b') / T := by
    have h : b / T + b' / T ≤ (b + b') / T := Nat.div_add_div_le_add_div
    omega
  let D (b m : ℕ) : Prop := SplitShellOrderDecomposition s (b + b / T) (c * (b + b / T)) m
  have hD : D (1 * (n - 1)) m := by
    refine subgroup_order_property_of_primitive_factors (B := 1) (n := n) (D := D)
      (fun b => SplitShellOrderDecomposition.one s _ _) ?_ ?_ ?_ m hm
    · intro b b' m k hm hk
      refine (hm.mul hk).mono (hadd b b') ?_
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (hadd b b')
    · intro b b' m hm hbb
      exact hm.mono (hbudget hbb) (Nat.mul_le_mul_left _ (hbudget hbb))
    · intro X _ N P Q hd hdn hprim hNP hPQ hN hP
      let _ : Fintype X := Fintype.ofFinite _
      let d := Nat.card X
      rw [Nat.one_mul]
      have hNdvd : Nat.card N ∣ d.factorial := by
        have h := N.card_subgroup_dvd_card
        rwa [Nat.card_perm] at h
      by_cases hdx : d ≤ x
      · apply SplitShellOrderDecomposition.of_primeRangeWeight_le Nat.card_pos
        rw [primeRangeWeight_eq_zero_of_dvd_factorial
          (fun p hp => ⟨(hpr p hp).1, hdx.trans_lt (hpr p hp).2.1⟩) hNdvd]
        exact Nat.zero_le _
      have hxd : x < d := lt_of_not_ge hdx
      have hx : T * d < x ^ 2 := (Nat.mul_le_mul_left T hdn).trans_lt hj
      have hTd : T < d := by
        apply Nat.lt_of_mul_lt_mul_right (a := d)
        calc
          T * d < x ^ 2 := hx
          _ = x * x := pow_two x
          _ < d * d := Nat.mul_self_lt_mul_self hxd
      have hdiv : 1 ≤ (d - 1) / T := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdb : d ≤ (d - 1) + (d - 1) / T := by omega
      have hc : 1 ≤ c := by omega
      by_cases ha : alternatingGroup X ≤ Q
      · have hd5 : 5 ≤ Nat.card X := by omega
        rcases card_subnormal_factor_of_alternating_le hd5 ha hNP hPQ hN hP with he | he | he
        · rw [he]
          exact SplitShellOrderDecomposition.one s _ _
        · rw [he, ← Nat.one_mul ((Nat.card X).factorial / 2)]
          exact SplitShellOrderDecomposition.of_factorial hd hdb (by decide)
            (by simp [primeRangeWeight])
        · rw [he]
          apply SplitShellOrderDecomposition.of_factorial hd hdb (by decide)
          exact ((primeRangeWeight_le_primeWeight s 2).trans_eq primeWeight_two).trans
            ((show 1 ≤ d by omega).trans (hdb.trans (Nat.le_mul_of_pos_left _ hc)))
      · apply SplitShellOrderDecomposition.of_primeRangeWeight_le Nat.card_pos
        have hw : primeRangeWeight s (Nat.card Q) ≤ c * d :=
          primitive_large_prime_shell_weight_le_mul_degree_at (X := X) (by omega) hFR hfixed
            (G := Q) hprim ha s hx hpr
        exact (primeRangeWeight_le_of_dvd s Nat.card_pos.ne'
          (Subgroup.card_dvd_of_le (hNP.trans hPQ))).trans (hw.trans (Nat.mul_le_mul_left c hdb))
  rw [Nat.one_mul] at hD
  exact hD.mono (hbudget (Nat.sub_le n 1)) (Nat.mul_le_mul_left _ (hbudget (Nat.sub_le n 1)))

/-- For every lower bound on the cutoff, some larger cutoff `R` has a
common-budget decomposition on every shell and a split decomposition with
remainder coefficient `44` on every shell above `R * √n`. -/
theorem exists_split_shell_order_decompositions (T : ℕ) :
    ∃ R B : ℕ, T ≤ R ∧ 21 ≤ R ^ 2 ∧ 0 < B ∧
      (∀ n j m : ℕ, m ∈ attainableOrders n →
        ShellOrderDecomposition (primeShell n j) (shellOrderCoefficientAt R B n j * n) m) ∧
      (∀ n j m : ℕ, R ^ 2 * n < (2 ^ j) ^ 2 → m ∈ attainableOrders n →
        SplitShellOrderDecomposition (primeShell n j) (n + n / R ^ 2)
          (44 * (n + n / R ^ 2)) m) := by
  obtain ⟨R₀, hR₀, hfixed₀⟩ := exists_largePrimeFixedPointBoundAt.{0}
  have hfixed : LargePrimeFixedPointBoundAt.{0} 21 (R₀ + T) :=
    @LargePrimeFixedPointBoundAt.mono 21 R₀ (R₀ + T) (Nat.le_add_right R₀ T) hfixed₀
  have hR : 21 ≤ (R₀ + T) ^ 2 := hR₀.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)
  obtain ⟨B, hB, hdecomp⟩ :=
    exists_shell_order_decomposition_of_fixed_points_at (by decide) hR hfixed
  exact ⟨R₀ + T, B, Nat.le_add_left T R₀, hR, hB, hdecomp, fun n j m hj hm =>
    split_shell_order_decomposition_of_fixed_points_at (by decide) hR hfixed hj hm⟩

end Erdos1163
