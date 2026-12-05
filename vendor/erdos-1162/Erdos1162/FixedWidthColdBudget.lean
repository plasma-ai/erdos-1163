module

public import Erdos1162.BenchmarkPointingGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-!
# Exponential budgets for fixed-width orbit deletion

Proves that `subgroupCountBenchmark` is positive and that `(b+s)^p ≤ (s+1)^p·2^{cb/2}` eventually
for `c > 0`. `strict_width_quadratic_expense` fits a placement polynomial, a constant and a linear
exponential into `2^{εb²}` for any `ε > 0` and all large `b`, and `strict_width_cold_budget` shows
that for a slope `a < ⌊w/2⌋/4` the charge `(b+w)_w·D·2^{ab}·|Sub(S_b)|`, divided by the benchmark at
degree `b+w`, is eventually at most `K·2^{-cb}` times `|Sub(S_b)| / subgroupCountBenchmark b`, with
`c = (⌊w/2⌋/4 - a)/2`.
-/

public section

open Filter Equiv
open scoped Topology

namespace Erdos1162

theorem subgroupCountBenchmark_pos (n : ℕ) : 0 < subgroupCountBenchmark n := by
  rw [← card_configuration_eq_benchmark]
  exact_mod_cast Nat.card_pos

/-- A shifted power is eventually at most its value at one times half of an
exponential: `(b + s)^p ≤ (s + 1)^p 2^(c b / 2)` for all large `b`. -/
theorem eventually_shifted_pow_le_mul_two_rpow (s p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ((b+s:ℕ):ℝ)^p ≤ ((s+1:ℕ):ℝ)^p*(2:ℝ)^(c*b/2) := by
  let a : ℝ := Real.log 2 * (c/2)
  let K : ℝ := ((s+1:ℕ):ℝ)^p
  have ha : 0 < a := mul_pos (Real.log_pos (by norm_num)) (by positivity)
  have ht : Tendsto (fun b : ℕ => ((b+s:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat s)
  have hK : 0 < K*Real.exp (-(a*s)) := by dsimp only [K]; positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop p ha).bound hK
  filter_upwards [ht.eventually h] with b hb
  change ‖((b+s:ℕ):ℝ)^p‖ ≤ K*Real.exp (-(a*s))*‖Real.exp (a*((b+s:ℕ):ℝ))‖ at hb
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hb
  have harg : -(a*s)+a*((b+s:ℕ):ℝ) = Real.log 2 * (c*b/2) := by
    push_cast
    dsimp only [a]
    ring
  rwa [mul_assoc,← Real.exp_add,harg,← Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))] at hb

/-- A fixed placement polynomial, a constant and a linear exponential
charge fit into any positive quadratic exponent eventually. -/
theorem strict_width_quadratic_expense (w d : ℕ) (D a ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      ((b+w).descFactorial w:ℝ)*D*((b+1:ℕ):ℝ)^d*(2:ℝ)^(a*b) ≤
        (2:ℝ)^(ε*(b:ℝ)^2) := by
  let s := w+1
  let p := w+d
  let K : ℝ := ((s+1:ℕ):ℝ)^p
  have hpoly := eventually_shifted_pow_le_mul_two_rpow s p (c := 2) (by norm_num)
  filter_upwards [hpoly,eventually_ge_atTop ⌈D*K⌉₊,eventually_ge_atTop ⌈(a+2)/ε⌉₊]
    with b hp hb hq
  have hD' : D*K ≤ (2:ℝ)^(b:ℝ) := calc
    _ ≤ ((⌈D*K⌉₊:ℕ):ℝ) := Nat.le_ceil _
    _ ≤ (b:ℝ) := by exact_mod_cast hb
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast (b.lt_two_pow_self).le
  have hw : ((b+w).descFactorial w:ℝ) ≤ ((b+s:ℕ):ℝ)^w := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+w) w).trans
      (Nat.pow_le_pow_left (by dsimp [s]; omega) w)
  have hd : ((b+1:ℕ):ℝ)^d ≤ ((b+s:ℕ):ℝ)^d := by
    exact_mod_cast Nat.pow_le_pow_left (by dsimp [s]; omega : b+1 ≤ b+s) d
  have hpolynomial : ((b+s:ℕ):ℝ)^p ≤ K*(2:ℝ)^(b:ℝ) := by
    rwa [mul_div_cancel_left₀ (b:ℝ) two_ne_zero] at hp
  have hlinear : a+2 ≤ ε*b := by
    rw [mul_comm ε]
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast hq)
  calc
    _ ≤ (D*((b+s:ℕ):ℝ)^p)*(2:ℝ)^(a*b) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (((b+s:ℕ):ℝ)^w*D)*((b+s:ℕ):ℝ)^d :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw hD) hd (by positivity) (by positivity)
        _ = _ := by dsimp [p]; rw [pow_add]; ring
    _ ≤ (D*(K*(2:ℝ)^(b:ℝ)))*(2:ℝ)^(a*b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpolynomial hD) (by positivity)
    _ = (D*K)*((2:ℝ)^(b:ℝ)*(2:ℝ)^(a*b)) := by ring
    _ ≤ (2:ℝ)^(b:ℝ)*((2:ℝ)^(b:ℝ)*(2:ℝ)^(a*b)) :=
      mul_le_mul_of_nonneg_right hD' (by positivity)
    _ = (2:ℝ)^((a+2)*b) := by
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hlinear (Nat.cast_nonneg (α := ℝ) b)]

/-- A fixed support and a fibre slope below its available exponent give a
vanishing coefficient on the total count in the exterior degree. -/
theorem strict_width_cold_budget (w : ℕ) (D a : ℝ) (hD : 0 ≤ D)
    (ha : a < ((w/2:ℕ):ℝ)/4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b))*
          Nat.card (Subgroup (Perm (Fin b))) / subgroupCountBenchmark (b+w) ≤
        K*(2:ℝ)^(-((((w/2:ℕ):ℝ)/4-a)/2)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))) : ℝ)/subgroupCountBenchmark b) := by
  let k : ℝ := ((w/2:ℕ):ℝ)/4
  let c := k-a
  let p := w+2
  let C := (4*(2:ℝ)^((((w/2:ℕ):ℝ)+1)/4))*D*2^p
  have hc : 0 < c := sub_pos.mpr ha
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C*((w+2:ℕ):ℝ)^p,by positivity,?_⟩
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow (w+1) p hc] with b hb
  have hb' : ((b+(w+1):ℕ):ℝ)^p*(2:ℝ)^(-c*b) ≤ ((w+1+1:ℕ):ℝ)^p*(2:ℝ)^(-(c/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*b/2+-c*b = -(c/2)*b by ring] at h
  let S : ℝ := (Nat.card (Subgroup (Perm (Fin b))) : ℝ)/subgroupCountBenchmark b
  let L : ℝ := ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark (b+w)
  have hS : 0 ≤ S := div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos b).le
  have hbase : ((b+w:ℕ):ℝ)+1 = ((b+(w+1):ℕ):ℝ) := by push_cast; ring
  have hpow : (2:ℝ)^(-k*b)*(2:ℝ)^(a*b) = (2:ℝ)^(-c*b) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    dsimp only [c]
    ring
  calc
    _ = L*(D*(2:ℝ)^(a*b))*S := by
      dsimp only [L,S]
      field_simp [(subgroupCountBenchmark_pos b).ne',(subgroupCountBenchmark_pos (b+w)).ne']
    _ ≤ ((4*(2:ℝ)^((((w/2:ℕ):ℝ)+1)/4))*
          (2*(((b+w:ℕ):ℝ)+1))^p*(2:ℝ)^(-k*b))*(D*(2:ℝ)^(a*b))*S :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (benchmark_pointing_le b w) (by positivity)) hS
    _ = (C*(((b+(w+1):ℕ):ℝ)^p*(2:ℝ)^(-c*b)))*S := by
      rw [hbase,mul_pow]
      calc
        _ = C*(((b+(w+1):ℕ):ℝ)^p*((2:ℝ)^(-k*b)*(2:ℝ)^(a*b)))*S := by dsimp only [C]; ring
        _ = _ := by rw [hpow]
    _ ≤ (C*(((w+1+1:ℕ):ℝ)^p*(2:ℝ)^(-(c/2)*b)))*S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hC) hS
    _ = _ := by dsimp only [S,c,k]; rw [show w+1+1 = w+2 by omega]; ring

end Erdos1162
