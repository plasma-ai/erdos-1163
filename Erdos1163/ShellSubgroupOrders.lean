module

public import Erdos1163.PrimitiveLargePrimeWeight
public import Erdos1163.ShellOrderDecomposition
public import Erdos1163.OrderShellEncoding
import Erdos1163.OrderDecompositionArithmetic
import Erdos1163.PrimeRangeOrderBudget
import Erdos1163.PrimitiveLogOrder
import Erdos1163.PrimitiveOrderFactors
import Erdos1163.SubgroupOrderDecomposition

/-!
# Shell decompositions of subgroup orders from fixed-point bounds

The coefficient `shellOrderCoefficientAt R B n j` is `B` when `R²*n < (2^j)²` and
`B*(Nat.log 2 n + 1)²` otherwise, with `shellOrderCoefficient` the case `R = 4`. Assuming
`LargePrimeFixedPointBoundAt F R` with `2 ≤ F ≤ R²`, some `B > 0` gives every attainable order of
`S_n` a `ShellOrderDecomposition` on each `primeShell n j` with budget
`shellOrderCoefficientAt R B n j * n` (`exists_shell_order_decomposition_of_fixed_points_at`).
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

/-- The upper prime ranges use a fixed linear budget. Ranges at most `R`
times the square root of the degree allow a squared logarithmic loss. -/
def shellOrderCoefficientAt (R B n j : ℕ) : ℕ :=
  if R ^ 2 * n < (2 ^ j : ℕ) ^ 2 then B else B * (Nat.log 2 n + 1) ^ 2

/-- The shell coefficient at the original cutoff. -/
abbrev shellOrderCoefficient (B n j : ℕ) : ℕ := shellOrderCoefficientAt 4 B n j

/-- The restricted fixed-point estimate suffices for a separate factorial
decomposition on each prime range, with the budget of that range. -/
theorem exists_shell_order_decomposition_of_fixed_points_at {F R : ℕ} (hF : 2 ≤ F)
    (hFR : F ≤ R ^ 2) (hfixed : LargePrimeFixedPointBoundAt.{0} F R) :
    ∃ B : ℕ, 0 < B ∧ ∀ n j m : ℕ, m ∈ attainableOrders n →
      ShellOrderDecomposition (primeShell n j) (shellOrderCoefficientAt R B n j * n) m := by
  classical
  obtain ⟨C, _, horder⟩ := primitive_card_le_sqrt_log
  let D := (8 * R) * C + 2 * (F + 1) + 24
  refine ⟨2 * D, by dsimp [D]; omega, ?_⟩
  intro n j m hm
  let s := primeShell n j
  let x := (2 : ℕ) ^ j
  let L := (Nat.log 2 n + 1) ^ 2
  let c := shellOrderCoefficientAt R D n j
  let b := shellOrderCoefficientAt R (2 * D) n j
  have hbc : b = 2 * c := by
    by_cases h : R ^ 2 * n < x ^ 2 <;> simp [b, c, shellOrderCoefficientAt, x, h, Nat.mul_assoc]
  have hDc : D ≤ c := by
    by_cases h : R ^ 2 * n < x ^ 2
    · simp [c, shellOrderCoefficientAt, x, h]
    · have hL : 0 < L := by dsimp [L]; positivity
      rw [show c = D * L from ite_eq_right h]
      exact Nat.le_mul_of_pos_right D hL
  have hpr (p : ℕ) (hp : p ∈ s) : p.Prime ∧ x < p ∧ p ≤ 2 * x := by
    obtain ⟨hpN, hlo, hhi⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hpN).2, hlo, by simpa only [x, pow_succ, Nat.mul_comm] using hhi⟩
  apply ShellOrderDecomposition.mono (C := b * n) ?_ (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
  refine subgroup_order_property_of_primitive_factors (B := b) (n := n)
    (D := ShellOrderDecomposition s) (ShellOrderDecomposition.one s) (fun h g => h.mul g)
    (fun h hle => h.mono hle) ?_ m hm
  intro X _ N P Q hd hdn hprim hNP hPQ hN hP
  let _ : Fintype X := Fintype.ofFinite _
  let d := Nat.card X
  have hdeg : d ≤ 2 * (d - 1) := by omega
  have hbudget : c * d ≤ b * (d - 1) := by
    rw [hbc, Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hdeg
  have hB : d ≤ b * (d - 1) :=
    (Nat.le_mul_of_pos_left _ (by dsimp [D] at hDc; omega : 0 < c)).trans hbudget
  by_cases ha : alternatingGroup X ≤ Q
  · by_cases hd5 : 5 ≤ d
    · rcases card_subnormal_factor_of_alternating_le hd5 ha hNP hPQ hN hP with he | he | he
      · rw [he]
        exact ShellOrderDecomposition.one s _
      · rw [he, ← Nat.one_mul ((Nat.card X).factorial / 2)]
        exact ShellOrderDecomposition.of_factorial hd hB (by decide) (by simp [primeRangeWeight])
      · rw [he]
        apply ShellOrderDecomposition.of_factorial hd hB (by decide)
        exact ((primeRangeWeight_le_primeWeight s 2).trans_eq primeWeight_two).trans
          ((by omega : 1 ≤ d).trans hB)
    · apply ShellOrderDecomposition.of_primeRangeWeight_le Nat.card_pos
      have hdiv : Nat.card N ∣ 24 := by
        have hNdiv := N.card_subgroup_dvd_card
        rw [Nat.card_perm] at hNdiv
        exact hNdiv.trans (Nat.factorial_dvd_factorial (show Nat.card X ≤ 4 by omega))
      have hw : primeRangeWeight s (Nat.card N) ≤ 24 :=
        ((primeRangeWeight_le_of_dvd s (by decide) hdiv).trans
          (primeRangeWeight_le_primeWeight s 24)).trans ((primeWeight_le_sub_one 24).trans (by decide))
      rw [hbc]
      exact hw.trans (by dsimp [D] at hDc; nlinarith)
  · apply ShellOrderDecomposition.of_primeRangeWeight_le Nat.card_pos
    refine (primeRangeWeight_le_of_dvd s Nat.card_pos.ne'
      (Subgroup.card_dvd_of_le (hNP.trans hPQ))).trans ?_
    apply le_trans _ hbudget
    by_cases hx : R ^ 2 * d < x ^ 2
    · have hw : primeRangeWeight s (Nat.card Q) ≤ (2 * (F + 1)) * d :=
        primitive_large_prime_shell_weight_le_mul_degree_at (X := X) hF hFR hfixed
          (G := Q) hprim ha s hx hpr
      exact hw.trans (Nat.mul_le_mul_right _ (by dsimp [D] at hDc; omega))
    · have hx' : x ^ 2 ≤ R ^ 2 * d := Nat.le_of_not_gt hx
      have hnx : ¬ R ^ 2 * n < x ^ 2 := not_lt_of_ge (hx'.trans (Nat.mul_le_mul_left _ hdn))
      have hL : (Nat.log 2 d + 1) ^ 2 ≤ L :=
        Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (b := 2) hdn) 1) 2
      have hw := sum_prime_range_weight_le_of_sqrt_log_bound_at (R := R) s Nat.card_pos (by omega : 0 < d)
        hx' (fun p hp => ⟨(hpr p hp).1.two_le, (hpr p hp).2.2⟩) (horder X Q hprim ha)
      calc
        _ ≤ ((8 * R) * C * (Nat.log 2 d + 1) ^ 2) * d := hw.trans_eq (by ac_rfl)
        _ ≤ (D * L) * d := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (by dsimp [D]; omega) hL)
        _ = _ := by simp [c, shellOrderCoefficientAt, x, hnx, L]

/-- The factorial decomposition at the original cutoff. -/
theorem exists_shell_order_decomposition_of_fixed_points (hfixed : RestrictedLargePrimeFixedPointBound.{0}) :
    ∃ B : ℕ, 0 < B ∧ ∀ n j m : ℕ, m ∈ attainableOrders n →
      ShellOrderDecomposition (primeShell n j) (shellOrderCoefficient B n j * n) m :=
  exists_shell_order_decomposition_of_fixed_points_at (F := 4) (R := 4)
    (by decide) (by decide) hfixed

end Erdos1163

/-- info: 'Erdos1163.exists_shell_order_decomposition_of_fixed_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_shell_order_decomposition_of_fixed_points
