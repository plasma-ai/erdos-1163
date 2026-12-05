module

public import Erdos1162.BenchmarkPointingGrowth
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.RemainderCount
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Benchmark savings for removing a large support

Writes the benchmark as `n!` times the number of subspaces of `F₂^⌊n/2⌋` times a sum of profile
weights, and bounds the number of subspaces of `F₂^r` below by `2^{r²/4 - 1/4}`. For all large `w`,
`benchmark_large_width_pointing` gives `(b+w)_w·benchmark(b)/benchmark(b+w) ≤ 2^{-w(b+w)/64}`, and
`large_width_marked_count_ratio` turns a count at most `(b+w)_w·D·|Sub(S_{b+v})|`, with `2v ≤ w` and
`D ≤ 2^{w(b+w)/512}`, into the forward bound `2^{-w(b+w)/256}` times the total ratio at `b + v`.
-/

public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem eventually_placement_log_le :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 (2*((n:ℝ)+1)) ≤ (n:ℝ)/1024 := by
  have hshift : Tendsto (fun n : ℕ => 2*((n:ℝ)+1)) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (tendsto_atTop.1 tendsto_natCast_atTop_atTop z).mono fun n hn => by
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog := hshift.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).def
    (show (0:ℝ) < 1/4096 by norm_num))
  filter_upwards [hlog,eventually_ge_atTop 1] with n hn hpos
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hpos
  have hc : Real.logb 2 (2*((n:ℝ)+1)) ≤ (1/4096:ℝ)*(2*((n:ℝ)+1)) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,
      abs_of_pos (show 0 < 2*((n:ℝ)+1) by positivity)]
      using (le_abs_self _).trans hn
  linarith

private theorem benchmark_eq_factorial_subspaces_weights (n : ℕ) :
    subgroupCountBenchmark n =
      (n.factorial : ℝ) * Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) *
        ∑ p ∈ profileFiber (n/2) (decide (n%2=1)), profileWeight p := by
  have hp : (decide (n%2=1)).toNat = n%2 := by
    have h := degree_from_rank_parity n
    omega
  unfold subgroupCountBenchmark
  dsimp only
  conv_lhs => rw [← hp,coeff_profile_series]

private theorem quadratic_le_subspace_count (r : ℕ) :
    (2:ℝ)^((r:ℝ)^2/4-1/4) ≤ Nat.card (Submodule (ZMod 2) (Fin r → ZMod 2)) := by
  let k := r/2
  have hk : k ≤ r := Nat.div_le_self ..
  have he : (r:ℝ)^2/4-1/4 ≤ (((r-k)*k:ℕ):ℝ) := by
    have hr : r = 2*k ∨ r = 2*k+1 := by dsimp [k]; omega
    rw [Nat.cast_mul,Nat.cast_sub hk]
    rcases hr with h | h <;> push_cast [h] <;> ring_nf <;> norm_num
  calc
    _ ≤ (2:ℝ)^((((r-k)*k:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ ≤ (binaryRankCount r k : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast pow_le_binaryRankCount r k hk
    _ ≤ _ := by exact_mod_cast (Finite.card_subtype_le _)

/-- Removing a large support gives a uniform pointing saving in its width
times the ambient degree. -/
theorem benchmark_large_width_pointing :
    ∀ᶠ w : ℕ in atTop, ∀ b : ℕ,
      ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b / subgroupCountBenchmark (b+w) ≤
        (2:ℝ)^(-(w:ℝ)*(b+w)/64) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp eventually_placement_log_le
  filter_upwards [eventually_ge_atTop (max T 16)] with w hw
  intro b
  let n := b+w
  let r := b/2
  let R := n/2
  let G (s : ℕ) : ℝ := Nat.card (Submodule (ZMod 2) (Fin s → ZMod 2))
  let A (m s : ℕ) : ℝ := ∑ p ∈ profileFiber s (decide (m%2=1)), profileWeight p
  let t := 2*((n:ℝ)+1)
  have hrR : r ≤ R := by dsimp [r,R,n]; omega
  have hRw : R-r ≤ w := by dsimp [R,r,n]; omega
  have hrn : r ≤ n := hrR.trans (Nat.div_le_self ..)
  have hR : (n:ℝ) ≤ 3*(R:ℝ) := by
    exact_mod_cast (show n ≤ 3*R by dsimp [R,n]; omega)
  have hdiff : (w:ℝ) ≤ 3*((R:ℝ)-(r:ℝ)) := by
    rw [← Nat.cast_sub hrR]
    exact_mod_cast (show w ≤ 3*(R-r) by dsimp [R,r,n]; omega)
  have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hA : A b r ≤ (2*t^(w+1))*A n R := by
    have h := profileWeight_sum_le_shifted r (R-r) (decide (b%2=1)) (decide (n%2=1))
    rw [Nat.add_sub_of_le hrR] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (profileWeight_sum_pos _ _).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pow_le_pow_left₀ (by positivity)
      (by dsimp [t]; linarith [show (R:ℝ) ≤ n by exact_mod_cast Nat.div_le_self n 2]) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hRw))
  have hG : G r ≤ 4*((n:ℝ)+1)*(2:ℝ)^((r:ℝ)^2/4) := by
    apply (card_binarySubspace_le_quadratic r).trans
    gcongr
  have hG' : (2:ℝ)^((R:ℝ)^2/4-1/4) ≤ G R := quadratic_le_subspace_count R
  have hdesc : (n.descFactorial w:ℝ)*(b.factorial:ℝ) = n.factorial := by
    have h := Nat.factorial_mul_descFactorial (n := n) (k := w) (by dsimp [n]; omega)
    rw [show n-w = b by dsimp [n]; omega,mul_comm] at h
    exact_mod_cast h
  have hB : subgroupCountBenchmark b = (b.factorial:ℝ)*G r*A b r :=
    benchmark_eq_factorial_subspaces_weights b
  have hN : subgroupCountBenchmark n = (n.factorial:ℝ)*G R*A n R :=
    benchmark_eq_factorial_subspaces_weights n
  have hpoly : 4*((n:ℝ)+1)*(2*t^(w+1)) ≤ t^(w+4) := by
    calc
      _ = 4*t*t^(w+1) := by dsimp [t]; ring
      _ ≤ t^2*t*t^(w+1) := by
        gcongr
        nlinarith only [mul_self_le_mul_self (show 0 ≤ (2:ℝ) by norm_num) ht]
      _ = _ := by rw [← pow_succ,← pow_add]; congr 1; omega
  have hlog := hT n (by dsimp [n]; omega)
  change Real.logb 2 t ≤ (n:ℝ)/1024 at hlog
  have hpow : t^(w+4) ≤ (2:ℝ)^(((w:ℝ)+4)*n/1024) := by
    rw [← Real.rpow_natCast, ← Real.rpow_logb (by norm_num : 0 < (2:ℝ))
      (by norm_num : (2:ℝ) ≠ 1) (show 0 < t by linarith), ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (w:ℝ)+4 by positivity)]
  have hn : (16:ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by dsimp [n]; omega)
  have hw' : (16:ℝ) ≤ w := by exact_mod_cast (show 16 ≤ w by omega)
  have hquad : (r:ℝ)^2/4+((w:ℝ)+4)*n/1024 ≤
      -(w:ℝ)*n/64+((R:ℝ)^2/4-1/4) := by
    have hsum : (n:ℝ) ≤ 3*((R:ℝ)+(r:ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hmul := mul_le_mul hdiff hsum (Nat.cast_nonneg (α := ℝ) n)
      (show 0 ≤ 3*((R:ℝ)-(r:ℝ)) by linarith [show (r:ℝ) ≤ R by exact_mod_cast hrR])
    have hlin := mul_le_mul_of_nonneg_right (show (w:ℝ)+4 ≤ 2*w by linarith)
      (Nat.cast_nonneg (α := ℝ) n)
    have hconst := mul_le_mul hw' hn (show (0:ℝ) ≤ 16 by norm_num)
      (Nat.cast_nonneg (α := ℝ) w)
    nlinarith only [hmul,hlin,hconst]
  apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
  rw [← Nat.cast_add]
  change (n.descFactorial w:ℝ)*subgroupCountBenchmark b ≤
    (2:ℝ)^(-(w:ℝ)*n/64)*subgroupCountBenchmark n
  rw [hB,hN,← mul_assoc _ _ (A b r),← mul_assoc _ (b.factorial:ℝ) (G r),hdesc]
  calc
    _ ≤ (n.factorial:ℝ)*((4*((n:ℝ)+1)*(2:ℝ)^((r:ℝ)^2/4))*((2*t^(w+1))*A n R)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hG hA (profileWeight_sum_pos _ _).le (by positivity))
        (Nat.cast_nonneg _)
    _ = (n.factorial:ℝ)*A n R*((4*((n:ℝ)+1)*(2*t^(w+1)))*(2:ℝ)^((r:ℝ)^2/4)) := by ring
    _ ≤ (n.factorial:ℝ)*A n R*((2:ℝ)^(((w:ℝ)+4)*n/1024)*(2:ℝ)^((r:ℝ)^2/4)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpoly.trans hpow) (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) (profileWeight_sum_pos _ _).le)
    _ ≤ (n.factorial:ℝ)*A n R*((2:ℝ)^(-(w:ℝ)*n/64)*(2:ℝ)^((R:ℝ)^2/4-1/4)) := by
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hquad]))
        (mul_nonneg (Nat.cast_nonneg _) (profileWeight_sum_pos _ _).le)
    _ ≤ (n.factorial:ℝ)*A n R*((2:ℝ)^(-(w:ℝ)*n/64)*G R) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG' (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) (profileWeight_sum_pos _ _).le)
    _ = _ := by ring

/-- A comparable action using at most half the support gives a normalized
forward row whenever the multiplicative count fits the uniform width budget. -/
theorem large_width_marked_count_ratio :
    ∀ᶠ w : ℕ in atTop, ∀ (b v D : ℕ) (S : Type) [Finite S], 2*v ≤ w →
      (D:ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/512) →
      Nat.card S ≤ (b+w).descFactorial w*D*Nat.card (Subgroup (Perm (Fin (b+v)))) →
      (Nat.card S:ℝ)/subgroupCountBenchmark (b+w) ≤
        (2:ℝ)^(-(w:ℝ)*(b+w)/256)*subgroupFamilyRatio (b+v) (fun _ => True) := by
  obtain ⟨W,hW⟩ := eventually_atTop.mp benchmark_large_width_pointing
  obtain ⟨T,hT⟩ := eventually_atTop.mp eventually_placement_log_le
  filter_upwards [eventually_ge_atTop (max (2*W) T)] with w hw
  intro b v D S _ hv hcost hraw
  let n := b+w
  let m := b+v
  let r := w-v
  have hr : 2*r ≥ w := by dsimp [r]; omega
  have he : m+r = n := by dsimp [m,r,n]; omega
  have hdesc : n.descFactorial w = m.descFactorial v*n.descFactorial r := by
    have h := Nat.descFactorial_mul_descFactorial (n := n) (show r ≤ w from Nat.sub_le ..)
    rw [show n-r = m by omega, show w-r = v by dsimp [r]; omega] at h
    exact h.symm
  have hp := hW r (by omega) m
  rw [he,show (m:ℝ)+(r:ℝ) = n by exact_mod_cast he] at hp
  let t := 2*((n:ℝ)+1)
  have hlog := hT n (by dsimp [n]; omega)
  change Real.logb 2 t ≤ (n:ℝ)/1024 at hlog
  have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlabels : (m.descFactorial v:ℝ) ≤ (2:ℝ)^((w:ℝ)*n/1024) := by
    calc
      _ ≤ (m:ℝ)^v := by exact_mod_cast Nat.descFactorial_le_pow m v
      _ ≤ t^v := pow_le_pow_left₀ (Nat.cast_nonneg _) (by
        dsimp [t]
        linarith [show (m:ℝ) ≤ n by exact_mod_cast (show m ≤ n by omega)]) _
      _ ≤ _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_logb (by norm_num : 0 < (2:ℝ))
          (by norm_num : (2:ℝ) ≠ 1) (show 0 < t by linarith), ← Real.rpow_mul (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h₁ := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) v)
        have h₂ := mul_le_mul_of_nonneg_left (show (v:ℝ) ≤ w by exact_mod_cast (show v ≤ w by omega))
          (show 0 ≤ (n:ℝ)/1024 by positivity)
        linarith only [h₁,h₂]
  have hbudget : (n.descFactorial w:ℝ)*D*subgroupCountBenchmark m/subgroupCountBenchmark n ≤
      (2:ℝ)^(-(w:ℝ)*n/256) := by
    calc
      _ = ((n.descFactorial r:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark n) *
          (m.descFactorial v:ℝ)*D := by rw [hdesc,Nat.cast_mul]; ring
      _ ≤ (2:ℝ)^(-(r:ℝ)*n/64)*(2:ℝ)^((w:ℝ)*n/1024)*(2:ℝ)^((w:ℝ)*n/512) := by
        apply mul_le_mul _ (show (D:ℝ) ≤ (2:ℝ)^((w:ℝ)*n/512) by simpa [n] using hcost)
          (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul hp hlabels (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_right (show (w:ℝ) ≤ 2*(r:ℝ) by exact_mod_cast hr)
          (Nat.cast_nonneg (α := ℝ) n),mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (Nat.cast_nonneg n)]
  have htotal : subgroupFamilyRatio m (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin m))):ℝ)/subgroupCountBenchmark m := by
    let e : {H : Subgroup (Perm (Fin m)) // True} ≃ Subgroup (Perm (Fin m)) :=
      ⟨Subtype.val,fun H => ⟨H,trivial⟩,fun _ => rfl,fun _ => rfl⟩
    rw [subgroupFamilyRatio,Nat.card_congr e]
  calc
    _ ≤ (n.descFactorial w:ℝ)*D*Nat.card (Subgroup (Perm (Fin m)))/subgroupCountBenchmark n := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hraw) (subgroupCountBenchmark_pos _).le
    _ = ((n.descFactorial w:ℝ)*D*subgroupCountBenchmark m/subgroupCountBenchmark n) *
          subgroupFamilyRatio m (fun _ => True) := by
      rw [htotal]
      field_simp [(subgroupCountBenchmark_pos m).ne', (subgroupCountBenchmark_pos n).ne']
    _ ≤ _ := by simpa only [n,m,Nat.cast_add] using
      mul_le_mul_of_nonneg_right hbudget (familyRatio_nonneg ..)

end Erdos1162

/-- info: 'Erdos1162.benchmark_large_width_pointing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.benchmark_large_width_pointing

/-- info: 'Erdos1162.large_width_marked_count_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_width_marked_count_ratio
