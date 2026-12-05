module

public import Erdos1162.BenchmarkPointingGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Quadratic upper bound for the subgroup count benchmark

For rank `R` and either parity, the sum of the profile weights in the corresponding fibre is at most
`2(R+1)^4`. Using this bound, `subgroupCountBenchmark_eventually_le_quadratic` shows that for every
`δ > 0`, `subgroupCountBenchmark n ≤ 2^((1/16+δ)n²)` for all sufficiently large `n`.
-/

public section

open Filter
open scoped BigOperators

namespace Erdos1162

private theorem orbitWeight_le_one {d : ℕ} (hd : 0 < d) (k : ℕ) : orbitWeight d k ≤ 1 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hfac : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold orbitWeight
  apply (div_le_one (by positivity)).mpr
  exact (pow_le_one₀ (by positivity) (by simpa using one_div_le_one_div_of_le zero_lt_one hd')).trans hfac

private theorem profileWeight_le_one (p : OrbitProfile) : profileWeight p ≤ 1 := by
  have hm : (1/6:ℝ)^p.2.toNat ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold profileWeight
  calc
    _ ≤ (1:ℝ)*1*1*1*1 := by
      gcongr <;> first
        | exact orbitWeight_le_one (by decide) _
        | unfold orbitWeight; positivity
    _ = _ := by norm_num

private theorem evenProfileFiber_card_le (R s : ℕ) :
    (evenProfileFiber R s).card ≤ (R+1)^4 := by
  unfold evenProfileFiber
  dsimp only
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp only [Finset.card_product, Finset.card_range]
  ring

private theorem profileWeight_sum_le (R : ℕ) (ε : Bool) :
    ∑ p ∈ profileFiber R ε, profileWeight p ≤ 2*((R:ℝ)+1)^4 := by
  have hcard : (profileFiber R ε).card ≤ 2*(R+1)^4 := by
    unfold profileFiber
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (R+1)^4+(R+1)^4 := by
        apply Nat.add_le_add
        · simpa only [Finset.card_product, Finset.card_singleton, mul_one]
            using evenProfileFiber_card_le R 0
        · cases ε
          · simp
          · simpa only [Bool.true_eq, ite_true, Finset.card_product, Finset.card_singleton, mul_one]
              using evenProfileFiber_card_le R 1
      _ = _ := by ring
  calc
    _ ≤ ∑ _p ∈ profileFiber R ε, (1:ℝ) :=
      Finset.sum_le_sum fun p _ => profileWeight_le_one p
    _ ≤ _ := by simpa using (show ((profileFiber R ε).card:ℝ) ≤ 2*((R:ℝ)+1)^4 by
      exact_mod_cast hcard)

/-- The leading term has an upper quadratic exponent with the same
coefficient as its lower bound. -/
theorem subgroupCountBenchmark_eventually_le_quadratic {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, subgroupCountBenchmark n ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  have hshift : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (tendsto_atTop.1 tendsto_natCast_atTop_atTop z).mono fun _ hz => by linarith
  have hlog := hshift.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).def
    (show 0 < δ/4 by positivity))
  filter_upwards [hlog,eventually_ge_atTop 8] with n hl hn
  let R := n/2
  have hRn : R ≤ n := Nat.div_le_self ..
  have hR : (R:ℝ) ≤ (n:ℝ)/2 := by
    have h := Nat.div_mul_le_self n 2
    dsimp only [R]
    have h' : (n/2:ℕ) * 2 ≤ n := h
    have h'' : ((n/2:ℕ):ℝ) * 2 ≤ n := by exact_mod_cast h'
    linarith
  have hG : (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)):ℝ) ≤
      4*((n:ℝ)+1)*(2:ℝ)^((n:ℝ)^2/16) := by
    apply (card_binarySubspace_le_quadratic R).trans
    apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by positivity)
    · gcongr
    · nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R) hR 2]
  have hP : ∑ p ∈ profileFiber R (decide (n%2=1)), profileWeight p ≤ 2*((n:ℝ)+1)^4 :=
    (profileWeight_sum_le _ _).trans (by gcongr)
  have hε : (decide (n%2=1)).toNat = n%2 := by
    have h := degree_from_rank_parity n
    omega
  have he : subgroupCountBenchmark n =
      (n.factorial:ℝ)*Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))*
        ∑ p ∈ profileFiber R (decide (n%2=1)), profileWeight p := by
    unfold subgroupCountBenchmark
    dsimp only [R]
    conv_lhs => rw [← hε,coeff_profile_series]
  have hfac : (n.factorial:ℝ) ≤ ((n:ℝ)+2)^n :=
    (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial:ℝ) ≤ (n:ℝ)^n).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hpoly : 8*((n:ℝ)+1)^5*(n.factorial:ℝ) ≤ ((n:ℝ)+2)^(n+8) := by
    calc
      _ ≤ ((n:ℝ)+2)^3*((n:ℝ)+2)^5*((n:ℝ)+2)^n := by
        have htwo : (2:ℝ) ≤ (n:ℝ)+2 := le_add_of_nonneg_left (Nat.cast_nonneg n)
        have hconst : (8:ℝ) ≤ ((n:ℝ)+2)^3 := by
          simpa only [show (2:ℝ)^3 = 8 by norm_num]
            using pow_le_pow_left₀ (by norm_num) htwo 3
        have hbase : ((n:ℝ)+1)^5 ≤ ((n:ℝ)+2)^5 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 5
        exact mul_le_mul (mul_le_mul hconst hbase (by positivity) (by positivity))
          hfac (by positivity) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,Nat.add_comm n]
  have hnR : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hlog' : Real.logb 2 ((n:ℝ)+2) ≤ (δ/4)*((n:ℝ)+2) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_pos (show 0 < (n:ℝ)+2 by positivity)]
      using (le_abs_self (Real.logb 2 ((n:ℝ)+2))).trans hl
  have hlog₀ : 0 ≤ Real.logb 2 ((n:ℝ)+2) := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcost : ((n:ℝ)+8)*Real.logb 2 ((n:ℝ)+2) ≤ δ*(n:ℝ)^2 := by
    calc
      _ ≤ (2*(n:ℝ))*((δ/4)*(2*(n:ℝ))) := by
        apply mul_le_mul (by linarith) (hlog'.trans ?_) hlog₀ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  rw [he]
  calc
    _ ≤ ((n.factorial:ℝ)*(4*((n:ℝ)+1)*(2:ℝ)^((n:ℝ)^2/16)))*(2*((n:ℝ)+1)^4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) hP
        (profileWeight_sum_pos _ _).le (by positivity)
    _ = (8*((n:ℝ)+1)^5*(n.factorial:ℝ))*(2:ℝ)^((n:ℝ)^2/16) := by ring
    _ ≤ ((n:ℝ)+2)^(n+8)*(2:ℝ)^((n:ℝ)^2/16) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (2:ℝ)^(((n:ℝ)+8)*Real.logb 2 ((n:ℝ)+2)+(n:ℝ)^2/16) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2),mul_comm ((n:ℝ)+8),Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (n:ℝ)+8 = ((n+8:ℕ):ℝ) by simp,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hcost])

/-- info: 'Erdos1162.subgroupCountBenchmark_eventually_le_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subgroupCountBenchmark_eventually_le_quadratic

end Erdos1162
