module

public import Erdos1163.Statement
import Erdos1163.ExplicitShellSum
import Erdos1163.ModerateShellEntropy
import Erdos1163.OrderShellScales
import Erdos1163.SplitShellSubgroupOrders
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit constant in the distinct-order upper bound

Let `K = (3√2/2) * (8/7 + 5 log 2) * √(4 log 2) * (1 + √44)`. For every `ε > 0`, all sufficiently
large `n` satisfy `logCount n ≤ (K + ε) * √(n / log n)` (`distinct_order_count_upper_explicit_add`).
Since `K < 125`, all sufficiently large `n` satisfy `logCount n ≤ 125 * √(n / log n)`
(`distinct_order_count_upper_explicit_proved`).
-/

@[expose] public section

open Filter

namespace Erdos1163

/-- Below a cutoff comparable to `√n`, the shells cost at most a constant times
`√n / log n * (1 + 3 * log log n)`. This is small compared with `√(n / log n)`. -/
private theorem sum_log_choose_le_of_moderate_shells_vanishing {A B U : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (J : ℕ) (M K : ℕ → ℕ) {n : ℝ},
      0 < n → 1 ≤ Real.log n → Real.sqrt n ≤ (2 : ℝ) ^ J → (2 : ℝ) ^ J ≤ U * Real.sqrt n →
      (∀ j ∈ s, j ≤ J) →
      (∀ j ∈ s, (M j : ℝ) ≤ A * (2 : ℝ) ^ j / Real.log n) →
      (∀ j ∈ s, (K j : ℝ) ≤ B * n * Real.log n ^ 2 / (2 : ℝ) ^ j) →
      (∑ j ∈ s, Real.log ((M j + K j).choose (K j) : ℝ)) ≤
        C * (Real.sqrt n / Real.log n) * (1 + 3 * Real.log (Real.log n)) := by
  obtain ⟨C, hC, hsum⟩ := sum_log_choose_le_of_moderate_dyadic_bounds
    (A := U * A) (by positivity) hB
  refine ⟨C, hC, ?_⟩
  intro s J M K n hn hL hJlo hJhi hs hM hK
  let L := Real.log n
  let b := Real.sqrt n / L
  let R := L ^ 3
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hb : 0 < b := by dsimp only [b]; positivity
  have hR : 1 ≤ R := one_le_pow₀ hL
  have hscale (j : ℕ) (hj : j ∈ s) : (2 : ℝ) ^ j = 2 ^ J * (1 / 2) ^ (J - j) := by
    have hp : (2 : ℝ) ^ J = 2 ^ j * 2 ^ (J - j) := by
      rw [← pow_add, Nat.add_sub_of_le (hs j hj)]
    rw [hp, div_pow, one_pow]
    field_simp
  have hM' (j : ℕ) (hj : j ∈ s) : (M j : ℝ) ≤ (U * A) * b * (1 / 2) ^ (J - j) := by
    calc
      _ ≤ A * (2 : ℝ) ^ j / L := hM j hj
      _ = A * ((2 : ℝ) ^ J / L) * (1 / 2) ^ (J - j) := by rw [hscale j hj]; ring
      _ ≤ A * (U * Real.sqrt n / L) * (1 / 2) ^ (J - j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hJhi hL₀.le) hA.le) (by positivity)
      _ = _ := by dsimp only [b]; ring
  have hnJ : n ≤ Real.sqrt n * (2 : ℝ) ^ J := by
    calc
      n = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hJlo (Real.sqrt_nonneg n)
  have hK' (j : ℕ) (hj : j ∈ s) : (K j : ℝ) ≤ B * b * R / (1 / 2) ^ (J - j) := by
    calc
      _ ≤ B * n * L ^ 2 / (2 : ℝ) ^ j := hK j hj
      _ ≤ B * (Real.sqrt n * (2 : ℝ) ^ J) * L ^ 2 / (2 : ℝ) ^ j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnJ hB.le) (by positivity)) (by positivity)
      _ = _ := by
        rw [hscale j hj]
        dsimp only [b, R]
        field_simp
  calc
    _ ≤ C * b * (1 + Real.log R) := hsum s J M K hb hR hs hM' hK'
    _ = _ := by
      dsimp only [b, R]
      rw [Real.log_pow]
      push_cast
      ring

/-- An amount whose square times `log n` is at most `ε ^ 2 * n` is at most
`ε * √(n / log n)`. -/
private theorem le_mul_sqrt_div_of_sq_mul_le {f ε x L : ℝ} (hε : 0 ≤ ε) (hL : 0 < L)
    (h : f ^ 2 * L ≤ ε ^ 2 * x) : f ≤ ε * Real.sqrt (x / L) := by
  rw [← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg ε)]
  apply Real.le_sqrt_of_sq_le
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hL).mpr h

/-- With the cutoff `2 ^ (log₂ n / 4 + 1)`, the small primes cost at most
`ε * √(n / log n)` in large degree. -/
private theorem eventually_small_primes_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((2 ^ (Nat.log 2 n / 4 + 1) + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
        ε * Real.sqrt ((n : ℝ) / Real.log n) := by
  have hlim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hδ : (0 : ℝ) < ε ^ 4 / 4096 := by positivity
  have hlog_tendsto : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_ge_atTop 2,
    hlog_tendsto.eventually_ge_atTop 1] with n hlog6 hn hlog₁
  let L := Real.log (n : ℝ)
  let z : ℝ := 2 ^ (Nat.log 2 n / 4 + 1)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hL : 0 < L := zero_lt_one.trans_le hlog₁
  have hz₁ : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hz4 : z ^ 4 ≤ 16 * (n : ℝ) := by
    have h : (2 ^ (Nat.log 2 n / 4 + 1)) ^ 4 ≤ 16 * n := by
      rw [← pow_mul]
      calc
        2 ^ ((Nat.log 2 n / 4 + 1) * 4) ≤ 2 ^ (Nat.log 2 n + 4) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        _ = 16 * 2 ^ Nat.log 2 n := by ring
        _ ≤ 16 * n := Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 2 (by omega))
    have h' : ((2 : ℝ) ^ (Nat.log 2 n / 4 + 1)) ^ 4 ≤ 16 * (n : ℝ) := by exact_mod_cast h
    exact h'
  have hL6 : L ^ 6 ≤ ε ^ 4 / 4096 * n := by
    have h : L ^ 6 / (1 * (n : ℝ) + 0) < ε ^ 4 / 4096 := hlog6
    rw [one_mul, add_zero, div_lt_iff₀ hn₀] at h
    exact h.le
  have hlog_succ : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have hh : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    simpa only [Nat.cast_add, Nat.cast_one, Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by positivity : 0 < (n : ℝ) + 1) hh)
  have hcast : ((2 ^ (Nat.log 2 n / 4 + 1) + 1 : ℕ) : ℝ) = z + 1 := by push_cast; rfl
  rw [hcast]
  calc
    (z + 1) * Real.log ((n + 1 : ℕ) : ℝ) ≤ (2 * z) * (2 * L) :=
      mul_le_mul (by linarith) hlog_succ (Real.log_nonneg (by norm_num)) (by positivity)
    _ ≤ _ := by
      apply le_mul_sqrt_div_of_sq_mul_le hε.le hL
      have hsq : (16 * z ^ 2 * L ^ 3) ^ 2 ≤ (ε ^ 2 * n) ^ 2 := by
        calc
          (16 * z ^ 2 * L ^ 3) ^ 2 = 256 * z ^ 4 * L ^ 6 := by ring
          _ ≤ 256 * (16 * n) * (ε ^ 4 / 4096 * n) := by gcongr
          _ = (ε ^ 2 * n) ^ 2 := by ring
      have h := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
      calc
        (2 * z * (2 * L)) ^ 2 * L = 16 * z ^ 2 * L ^ 3 := by ring
        _ ≤ _ := h

/-- The moderate-shell bound is eventually at most `ε * √(n / log n)`, since
`log log n` is small compared with `√(log n)`. -/
private theorem eventually_moderate_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (Real.sqrt n / Real.log n) * (1 + 3 * Real.log (Real.log n)) ≤
      ε * Real.sqrt ((n : ℝ) / Real.log n) := by
  let K := max 1 (13 * C / ε)
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hlog_tendsto : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_tendsto.eventually_ge_atTop (K ^ 4)] with n hLK
  let L := Real.log (n : ℝ)
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK₁
  have hL₁ : 1 ≤ L := hK4.trans hLK
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  let y := Real.sqrt (Real.sqrt L)
  have hy2 : y ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy4 : y ^ 4 = L := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, hy2, Real.sq_sqrt hL₀.le]
  have hyK : K ≤ y :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp
      (hy4 ▸ hLK)
  have hy₁ : 1 ≤ y := hK₁.trans hyK
  have hlogL : Real.log L = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]
    push_cast
    ring
  have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hbound : 1 + 3 * Real.log L ≤ 13 * y := by
    rw [hlogL]
    linarith
  have hCy : 13 * C ≤ ε * y := by
    have h : 13 * C / ε ≤ y := (le_max_right _ _).trans hyK
    rw [div_le_iff₀ hε] at h
    linarith
  have hsqrt : Real.sqrt ((n : ℝ) / L) = Real.sqrt n / y ^ 2 := by
    rw [hy2, Real.sqrt_div (Nat.cast_nonneg n)]
  have hy₀ : 0 < y := by linarith
  change C * (Real.sqrt n / L) * (1 + 3 * Real.log L) ≤ ε * Real.sqrt ((n : ℝ) / L)
  rw [hsqrt, ← hy4]
  calc
    C * (Real.sqrt n / y ^ 4) * (1 + 3 * Real.log (y ^ 4)) ≤
        C * (Real.sqrt n / y ^ 4) * (13 * y) := by
      rw [hy4]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (13 * C) * Real.sqrt n / y ^ 3 := by
      field_simp
    _ ≤ (ε * y) * Real.sqrt n / y ^ 3 := by gcongr
    _ = _ := by
      field_simp

/-- If the degree is at most `2 ^ (a * j)`, the primes in the shell
`(2 ^ j, 2 ^ (j + 1)]` number at most `2 * a * log 2 * 2 ^ j / log n`. -/
private theorem card_primeShell_le_of_le_pow {n j a : ℕ} (hn : 2 ≤ n)
    (hnj : n ≤ 2 ^ (a * j)) :
    ((primeShell n j).card : ℝ) ≤ (2 * a * Real.log 2) * (2 : ℝ) ^ j / Real.log n := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hcount : ((primeShell n j).card : ℝ) * j ≤ 2 * (2 : ℝ) ^ j := by
    have h := card_primeShell_mul_le n j
    rw [pow_succ] at h
    calc
      ((primeShell n j).card : ℝ) * j = (((primeShell n j).card * j : ℕ) : ℝ) := by
        push_cast
        rfl
      _ ≤ ((2 ^ j * 2 : ℕ) : ℝ) := by exact_mod_cast h
      _ = _ := by push_cast; ring
  have hlogn : Real.log (n : ℝ) ≤ a * j * Real.log 2 := by
    have h : (n : ℝ) ≤ 2 ^ (a * j) := by exact_mod_cast hnj
    calc
      Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (a * j)) := Real.log_le_log (by positivity) h
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  rw [le_div_iff₀ hlog]
  calc
    ((primeShell n j).card : ℝ) * Real.log n ≤ (primeShell n j).card * (a * j * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _)
    _ = (a * Real.log 2) * (((primeShell n j).card : ℝ) * j) := by ring
    _ ≤ (a * Real.log 2) * (2 * (2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring

/-- For every `ε > 0`, the logarithmic count of distinct subgroup orders is at most
`(3√2/2 · (8/7 + 5 log 2) · √(4 log 2) · (1 + √44) + ε) · √(n / log n)` in large
degree. The four factors come from the dyadic phase of the shell center, the
geometric sums over shells, the prime count `2 ^ (j + 1) / j` on a dyadic shell,
and the factorial and remainder budgets `n + ⌊n/R²⌋` and `44 * (n + ⌊n/R²⌋)` on each large
shell. -/
theorem distinct_order_count_upper_explicit_add {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, logCount n ≤
      (3 * Real.sqrt 2 / 2 * (8 / 7 + 5 * Real.log 2) * Real.sqrt (4 * Real.log 2) *
        (1 + Real.sqrt 44) + ε) * Real.sqrt ((n : ℝ) / Real.log n) := by
  classical
  let Γ := 3 * Real.sqrt 2 / 2 * (8 / 7 + 5 * Real.log 2)
  let C₀ := Γ * Real.sqrt (4 * Real.log 2) * (1 + Real.sqrt 44)
  change ∃ N : ℕ, ∀ n ≥ N, logCount n ≤ (C₀ + ε) * Real.sqrt ((n : ℝ) / Real.log n)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ : 0 < Γ := by positivity
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * C₀ / ε)
  obtain ⟨R, Bm, hTR, hR21, hBm, hcommon, hsplit⟩ := exists_split_shell_order_decompositions T
  have hR₁ : 1 ≤ R := by
    by_contra! h
    have hz : R = 0 := by omega
    rw [hz] at hR21
    norm_num at hR21
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR₁
  have hR₀ : (0 : ℝ) < R := zero_lt_one.trans_le hR'
  let δ : ℝ := 1 / (R : ℝ) ^ 2
  have hδ₀ : 0 ≤ δ := by positivity
  have hδ : C₀ * δ ≤ ε / 2 := by
    have hTpos : (0 : ℝ) < T := (by positivity : (0 : ℝ) ≤ 2 * C₀ / ε).trans_lt hT
    have hTR' : (T : ℝ) ≤ R := by exact_mod_cast hTR
    have hδR : δ ≤ 1 / (T : ℝ) := by
      dsimp only [δ]
      apply one_div_le_one_div_of_le hTpos
      exact hTR'.trans (le_self_pow₀ hR' two_ne_zero)
    have h1 : 2 * C₀ < ε * T := by
      have h := (div_lt_iff₀ hε).mp hT
      linarith
    calc
      C₀ * δ ≤ C₀ * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_left hδR hC₀.le
      _ ≤ ε / 2 := by
        rw [mul_one_div, div_le_div_iff₀ hTpos (by norm_num)]
        linarith
  let c : ℝ := 1 / Real.log 2 + 1
  have hc : 0 < c := by positivity
  let Bbig : ℕ := 88 + Bm
  obtain ⟨Cmid, hCmid, hsum_mid⟩ := sum_log_choose_le_of_moderate_shells_vanishing
    (A := 8 * Real.log 2) (B := (Bbig : ℝ) * c ^ 2) (U := 2 * (R : ℝ))
    (by positivity) (by positivity) (by positivity)
  have hlog_tendsto : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 3, hlog_tendsto.eventually_ge_atTop 1,
    eventually_small_primes_le (ε := ε / 4) (by positivity),
    eventually_moderate_le (C := Cmid) (ε := ε / 8) hCmid (by positivity)]
    with n hn₃ hlog₁ hsmall hmid
  let Ls := Nat.log 2 n / 4 + 1
  have hLs : 1 ≤ Ls := Nat.le_add_left 1 _
  have hn₃' : (3 : ℝ) ≤ n := by exact_mod_cast hn₃
  have hn₀ : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog₁
  let b := Real.sqrt ((n : ℝ) / Real.log n)
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos hn₀ hlog)
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hcutoff : Real.sqrt (n : ℝ) ≤ (R : ℝ) * Real.sqrt n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR' (Real.sqrt_nonneg (n : ℝ))
  obtain ⟨Jfloor, hJfloor_lo, hJfloor_hi⟩ := exists_dyadic_cutoff (hsqrt.trans hcutoff)
  let Jmid := Jfloor + 1
  let s := orderShellIndices n Ls
  let sMid := s.filter (· ≤ Jmid)
  let sHigh := s.filter (fun j => ¬ j ≤ Jmid)
  let high (j : ℕ) : Prop := R ^ 2 * n < (2 ^ j) ^ 2
  let Af (j : ℕ) : ℕ := if high j then n + n / R ^ 2 else shellOrderCoefficientAt R Bm n j * n
  let Aw (j : ℕ) : ℕ :=
    if high j then 44 * (n + n / R ^ 2) else shellOrderCoefficientAt R Bm n j * n
  let M (j : ℕ) := (primeShell n j).card
  let Kf (j : ℕ) := Af j / 2 ^ j
  let Kw (j : ℕ) := Aw j / 2 ^ j
  have hdecomp : ∀ j ∈ s, ∀ m ∈ attainableOrders n,
      SplitShellOrderDecomposition (primeShell n j) (Af j) (Aw j) m := by
    intro j _ m hm
    by_cases hj : high j
    · simp only [Af, Aw, ite_eq_left hj]
      exact hsplit n j m hj hm
    · simp only [Af, Aw, ite_eq_right hj]
      exact SplitShellOrderDecomposition.of_shell (hcommon n j m hm)
  let qf (j : ℕ) : ℝ := (M j + Kf j).choose (Kf j)
  let qw (j : ℕ) : ℝ := (M j + Kw j).choose (Kw j)
  have hqf (j : ℕ) : 0 < qf j := by
    dsimp only [qf]
    exact_mod_cast Nat.choose_pos (Nat.le_add_left (Kf j) (M j))
  have hqw (j : ℕ) : 0 < qw j := by
    dsimp only [qw]
    exact_mod_cast Nat.choose_pos (Nat.le_add_left (Kw j) (M j))
  have hq' : ∀ j ∈ s, qf j * qw j ≠ 0 := fun j _ => (mul_pos (hqf j) (hqw j)).ne'
  have hcard : ((attainableOrders n).ncard : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (2 ^ Ls + 1) * ∏ j ∈ s, qf j * qw j := by
    dsimp only [qf, qw, M, Kf, Kw, s]
    exact_mod_cast card_attainableOrders_le_of_split_shell_decomposition n Ls Af Aw hLs hdecomp
  have hone : 1 ∈ attainableOrders n := ⟨⊥, by simp⟩
  have hpos : 0 < ((attainableOrders n).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range _)).2 ⟨1, hone⟩
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hlog_count : logCount n ≤ ((2 ^ Ls + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) +
      ((∑ j ∈ sMid, (Real.log (qf j) + Real.log (qw j))) +
        ((∑ j ∈ sHigh, Real.log (qf j)) + ∑ j ∈ sHigh, Real.log (qw j))) := by
    calc
      logCount n ≤ Real.log (((n + 1 : ℕ) : ℝ) ^ (2 ^ Ls + 1) * ∏ j ∈ s, qf j * qw j) :=
        Real.log_le_log hpos hcard
      _ = ((2 ^ Ls + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) +
          ∑ j ∈ s, (Real.log (qf j) + Real.log (qw j)) := by
        rw [Real.log_mul (pow_ne_zero _ hn') (Finset.prod_ne_zero_iff.mpr hq'),
          Real.log_pow, Real.log_prod hq']
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Real.log_mul (hqf j).ne' (hqw j).ne'
      _ = _ := by
        rw [← Finset.sum_filter_add_sum_filter_not s (· ≤ Jmid), ← Finset.sum_add_distrib]
  have hshell (j : ℕ) (hj : j ∈ s) : n ≤ 2 ^ (4 * j) := by
    have hjL : Ls ≤ j := (Finset.mem_filter.mp hj).2
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    exact h.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hM_mid (j : ℕ) (hj : j ∈ sMid) :
      (M j : ℝ) ≤ (8 * Real.log 2) * (2 : ℝ) ^ j / Real.log n := by
    have h := card_primeShell_le_of_le_pow (by omega) (hshell j (Finset.mem_filter.mp hj).1)
    push_cast at h
    convert h using 3
    ring
  have hlog_nat : (Nat.log 2 n : ℝ) + 1 ≤ c * Real.log n := by
    have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at h
    calc
      _ ≤ Real.log n / Real.log 2 + Real.log n :=
        add_le_add ((le_div_iff₀ hlog₂).mpr h) hlog₁
      _ = _ := by dsimp only [c]; ring
  have hbudget_nat (j : ℕ) : Af j ≤ Bbig * (Nat.log 2 n + 1) ^ 2 * n ∧
      Aw j ≤ Bbig * (Nat.log 2 n + 1) ^ 2 * n := by
    have hL : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hdiv : n / R ^ 2 ≤ n := Nat.div_le_self _ _
    by_cases hj : high j
    · simp only [Af, Aw, ite_eq_left hj]
      constructor
      · calc
          n + n / R ^ 2 ≤ 88 * 1 * n := by omega
          _ ≤ Bbig * (Nat.log 2 n + 1) ^ 2 * n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right 88 Bm) hL)
      · calc
          44 * (n + n / R ^ 2) ≤ 88 * 1 * n := by omega
          _ ≤ Bbig * (Nat.log 2 n + 1) ^ 2 * n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right 88 Bm) hL)
    · have hcoef : shellOrderCoefficientAt R Bm n j * n ≤ Bbig * (Nat.log 2 n + 1) ^ 2 * n := by
        apply Nat.mul_le_mul_right
        unfold shellOrderCoefficientAt
        rw [ite_eq_right hj]
        exact Nat.mul_le_mul_right _ (Nat.le_add_left Bm 88)
      simp only [Af, Aw, ite_eq_right hj]
      exact ⟨hcoef, hcoef⟩
  have hK_mid {A' : ℕ} (hA' : A' ≤ Bbig * (Nat.log 2 n + 1) ^ 2 * n) (j : ℕ) :
      ((A' / 2 ^ j : ℕ) : ℝ) ≤
        ((Bbig : ℝ) * c ^ 2) * n * Real.log n ^ 2 / (2 : ℝ) ^ j := by
    calc
      ((A' / 2 ^ j : ℕ) : ℝ) ≤ (A' : ℝ) / ((2 ^ j : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ ((Bbig * (Nat.log 2 n + 1) ^ 2 * n : ℕ) : ℝ) / (2 : ℝ) ^ j := by
        push_cast
        gcongr
        exact_mod_cast hA'
      _ ≤ ((Bbig : ℝ) * (c * Real.log n) ^ 2 * n) / (2 : ℝ) ^ j := by
        push_cast
        gcongr
      _ = _ := by ring
  have hJmid_lo : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ Jmid := hcutoff.trans hJfloor_hi.le
  have hJmid_hi : (2 : ℝ) ^ Jmid ≤ (2 * (R : ℝ)) * Real.sqrt (n : ℝ) := by
    dsimp only [Jmid]
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hJfloor_lo (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hmid_le (Kx : ℕ → ℕ) (hKx : ∀ j ∈ sMid, (Kx j : ℝ) ≤
      ((Bbig : ℝ) * c ^ 2) * n * Real.log n ^ 2 / (2 : ℝ) ^ j) :
      ∑ j ∈ sMid, Real.log ((M j + Kx j).choose (Kx j) : ℝ) ≤ ε / 8 * b :=
    (hsum_mid sMid Jmid M Kx hn₀ hlog₁ hJmid_lo hJmid_hi
      (fun _ hj => (Finset.mem_filter.mp hj).2) hM_mid hKx).trans hmid
  have hmid_f := hmid_le Kf fun j _ => hK_mid (hbudget_nat j).1 j
  have hmid_w := hmid_le Kw fun j _ => hK_mid (hbudget_nat j).2 j
  have hhigh (j : ℕ) (hj : j ∈ sHigh) : high j := by
    have hjmid : Jmid ≤ j := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)
    have hp : (R : ℝ) * Real.sqrt (n : ℝ) < (2 : ℝ) ^ j :=
      hJfloor_hi.trans_le (pow_le_pow_right₀ (by norm_num) hjmid)
    have hreal : (R : ℝ) ^ 2 * n < ((2 : ℝ) ^ j) ^ 2 := by
      calc
        _ = ((R : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn₀.le]
        _ < _ := pow_lt_pow_left₀ hp (by positivity) (by decide)
    change R ^ 2 * n < (2 ^ j) ^ 2
    exact_mod_cast hreal
  let U := 4 * Real.log 2 / Real.log n
  have hU : 0 < U := by positivity
  have hM_high (j : ℕ) (hj : j ∈ sHigh) : (M j : ℝ) ≤ U * 2 ^ j := by
    have hnj : n ≤ 2 ^ (2 * j) := by
      have h := hhigh j hj
      change R ^ 2 * n < (2 ^ j) ^ 2 at h
      rw [pow_mul, ← pow_mul, Nat.mul_comm, pow_mul]
      exact ((Nat.le_mul_of_pos_left n (by positivity)).trans h.le)
    have h := card_primeShell_le_of_le_pow (by omega) hnj
    push_cast at h
    refine h.trans_eq ?_
    dsimp only [U]
    ring
  have hdivR : ((n / R ^ 2 : ℕ) : ℝ) ≤ n * δ := by
    calc
      ((n / R ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) / ((R ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = _ := by dsimp only [δ]; push_cast; ring
  have hK_high (k : ℕ) (hk : 0 < k) (j : ℕ) :
      (((k * (n + n / R ^ 2)) / 2 ^ j : ℕ) : ℝ) ≤ (k * (n * (1 + δ))) / 2 ^ j := by
    calc
      (((k * (n + n / R ^ 2)) / 2 ^ j : ℕ) : ℝ) ≤
          ((k * (n + n / R ^ 2) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ _ := by
        push_cast
        gcongr
        linarith
  have hUV (k : ℝ) (hk : 1 ≤ k) : U ≤ 2 * (k * (n * (1 + δ))) := by
    have hU4 : U ≤ 4 * Real.log 2 := by
      dsimp only [U]
      exact div_le_self (by positivity) hlog₁
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    have hn : (n : ℝ) ≤ n * (1 + δ) := le_mul_of_one_le_right hn₀.le (by linarith)
    have hkn : n * (1 + δ) ≤ k * (n * (1 + δ)) := le_mul_of_one_le_left (by positivity) hk
    linarith
  have hhigh_f : ∑ j ∈ sHigh, Real.log (qf j) ≤
      Γ * Real.sqrt (U * (1 * (n * (1 + δ)))) := by
    refine sum_log_choose_le_of_dyadic_product_bounds hU (hUV 1 le_rfl) sHigh M Kf hM_high ?_
    intro j hj
    have h := hK_high 1 one_pos j
    simp only [Kf, Af, ite_eq_left (hhigh j hj)]
    simpa only [Nat.one_mul, Nat.cast_one] using h
  have hhigh_w : ∑ j ∈ sHigh, Real.log (qw j) ≤
      Γ * Real.sqrt (U * (44 * (n * (1 + δ)))) := by
    refine sum_log_choose_le_of_dyadic_product_bounds hU (hUV 44 (by norm_num)) sHigh M Kw
      hM_high ?_
    intro j hj
    have h := hK_high 44 (by norm_num) j
    simp only [Kw, Aw, ite_eq_left (hhigh j hj)]
    exact_mod_cast h
  have hsqrt_f : Real.sqrt (U * (1 * (n * (1 + δ)))) =
      Real.sqrt (4 * Real.log 2) * Real.sqrt (1 + δ) * b := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [U]
    field_simp
  have hsqrt_w : Real.sqrt (U * (44 * (n * (1 + δ)))) =
      Real.sqrt (4 * Real.log 2) * Real.sqrt 44 * Real.sqrt (1 + δ) * b := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [U]
    field_simp
  have hsqrtδ : Real.sqrt (1 + δ) ≤ 1 + δ := by
    rw [Real.sqrt_le_left (by positivity)]
    have h : (1 + δ) ^ 2 = (1 + δ) + δ * (1 + δ) := by ring
    have h' : 0 ≤ δ * (1 + δ) := by positivity
    linarith
  have hhigh_sum : (∑ j ∈ sHigh, Real.log (qf j)) + ∑ j ∈ sHigh, Real.log (qw j) ≤
      (C₀ + ε / 2) * b := by
    calc
      _ ≤ Γ * (Real.sqrt (4 * Real.log 2) * Real.sqrt (1 + δ) * b) +
          Γ * (Real.sqrt (4 * Real.log 2) * Real.sqrt 44 * Real.sqrt (1 + δ) * b) := by
        rw [← hsqrt_f, ← hsqrt_w]
        exact add_le_add hhigh_f hhigh_w
      _ = C₀ * Real.sqrt (1 + δ) * b := by dsimp only [C₀]; ring
      _ ≤ C₀ * (1 + δ) * b := by gcongr
      _ = (C₀ + C₀ * δ) * b := by ring
      _ ≤ (C₀ + ε / 2) * b := by gcongr
  calc
    logCount n ≤ ε / 4 * b + ((ε / 8 * b + ε / 8 * b) + (C₀ + ε / 2) * b) := by
      refine hlog_count.trans (add_le_add hsmall (add_le_add ?_ hhigh_sum))
      rw [Finset.sum_add_distrib]
      exact add_le_add hmid_f hmid_w
    _ = (C₀ + ε) * b := by ring

/-- The explicit constant is less than `125`. -/
private theorem explicit_upper_constant_lt :
    3 * Real.sqrt 2 / 2 * (8 / 7 + 5 * Real.log 2) * Real.sqrt (4 * Real.log 2) *
      (1 + Real.sqrt 44) < 125 := by
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : Real.sqrt 2 ≤ 1.41422 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h₂ : Real.sqrt (4 * Real.log 2) ≤ 1.66511 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have h₃ : Real.sqrt 44 ≤ 6.63325 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h : 3 * Real.sqrt 2 / 2 * (8 / 7 + 5 * Real.log 2) * Real.sqrt (4 * Real.log 2) *
      (1 + Real.sqrt 44) ≤
      3 * 1.41422 / 2 * (8 / 7 + 5 * 0.6931471808) * 1.66511 * (1 + 6.63325) := by
    gcongr
  have h' : (3 * 1.41422 / 2 * (8 / 7 + 5 * 0.6931471808) * 1.66511 * (1 + 6.63325) : ℝ) <
      125 := by
    norm_num
  exact h.trans_lt h'

/-- The logarithmic count of distinct subgroup orders is at most
`125 * √(n / log n)` in large degree. -/
theorem distinct_order_count_upper_explicit_proved :
    ∃ N : ℕ, ∀ n ≥ N, logCount n ≤ 125 * Real.sqrt ((n : ℝ) / Real.log n) := by
  obtain ⟨N, hN⟩ :=
    distinct_order_count_upper_explicit_add (sub_pos.mpr explicit_upper_constant_lt)
  exact ⟨N, fun n hn => (hN n hn).trans_eq (by ring)⟩

/-- info: 'Erdos1163.distinct_order_count_upper_explicit_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_order_count_upper_explicit_proved

/-- info: 'Erdos1163.distinct_order_count_upper_explicit_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_order_count_upper_explicit_add

end Erdos1163
