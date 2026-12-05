module

public import Erdos1162.FiveAdditiveDeletion
public import Erdos1162.OrbitFibreMoment
import all Erdos1162.FiveAdditiveDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward row from a weighted ten-to-six comparison

Given `|OrbitQuotientMap J U| ≤ D 5^⌊b/5⌋ |OrbitQuotientMap J V|` for `U ≤ S_10`, `V ≤ S_6` and
every `J ≤ S_b`, `ten_six_weighted_comparison_forward_row` bounds, for all large `n`, the family
ratio of subgroups inducing `U` by `K 2^(-n/256) / n` times the sum of the total ratios below `n`,
in both ambient parities. The proof charges the placement cost to degree `b + 6` with a saving of
`2^(-(b+6)/128)`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem card_ten_six_weighted_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)*Nat.card (OrbitQuotientMap J V)) :
    Nat.card {H : Subgroup (Perm (Fin (b+10))) // ∃ u, InducesLocalAction H u U} ≤
      (b+10).descFactorial 10*(D*5^(b/5)*subgroupCount (b+6)) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 10 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (by simpa using orbitQuotientMap_tail_le b 6 0 0 V)

private theorem ten_six_weighted_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+10).descFactorial 10:ℝ)*((D:ℝ)*(5:ℝ)^(b/5)*subgroupCount (b+6)) /
          subgroupCountBenchmark (b+10) ≤
        K*(2:ℝ)^(-(1/128:ℝ)*((b+6:ℕ):ℝ))*totalRatio (b+6) := by
  obtain ⟨K,hK,hbudget⟩ :=
    strict_width_cold_budget 4 D (7/15) (Nat.cast_nonneg D) (by norm_num)
  have hshift : Tendsto (fun b : ℕ => b+6) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun b hb => by omega⟩
  refine ⟨K,hK,?_⟩
  filter_upwards [hshift.eventually hbudget, hshift.eventually
    (eventually_shifted_pow_le_mul_two_rpow 0 6 (c := 1/60) (by norm_num))]
    with b hb hp
  let t := b+6
  have ht : t+4 = b+10 := rfl
  have hfactor : ((b+10).descFactorial 10:ℝ) =
      (t.descFactorial 6:ℝ)*((b+10).descFactorial 4:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+10) (show 4 ≤ 10 by decide)).symm
    rw [show b+10-4=t by dsimp [t]; omega, show (10:ℕ)-4=6 by decide] at h
    exact_mod_cast h
  have hpow : (5:ℝ)^(b/5) ≤ (2:ℝ)^((7/15:ℝ)*(t:ℝ)) := by
    apply (five_power_floor_le b).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show b ≤ t by dsimp [t]; omega)) (by norm_num)
  have hdesc : (t.descFactorial 6:ℝ) ≤ (t:ℝ)^6 := by
    exact_mod_cast Nat.descFactorial_le_pow t 6
  change ((t+4).descFactorial 4:ℝ)*((D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ)))*
      subgroupCount t / subgroupCountBenchmark (t+4) ≤ _ at hb
  rw [ht] at hb
  have hb' : ((b+10).descFactorial 4:ℝ)*((D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ)))*
      subgroupCount t / subgroupCountBenchmark (b+10) ≤
        K*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ))*totalRatio t := by
    simpa only [five_count_ratio_eq_total,Nat.reduceDiv,Nat.cast_ofNat,
      show -(((2:ℝ)/4-7/15)/2) = -(1/60) by norm_num] using hb
  have hp' : (t:ℝ)^6*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ)) ≤ (2:ℝ)^(-(1/128:ℝ)*(t:ℝ)) := by
    have h : (t:ℝ)^6*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ)) ≤ (2:ℝ)^(-(1/120:ℝ)*(t:ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/60:ℝ)*(t:ℝ)))
      rw [mul_assoc,← Real.rpow_add (by norm_num)] at h
      simpa only [t,Nat.add_zero,Nat.reduceAdd,Nat.cast_one,one_pow,one_mul,
        show (1/60:ℝ)*((b+6:ℕ):ℝ)/2+-(1/60:ℝ)*((b+6:ℕ):ℝ) = -(1/120:ℝ)*((b+6:ℕ):ℝ) by ring]
        using h
    apply h.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) t]
  change _ ≤ K*(2:ℝ)^(-(1/128:ℝ)*(t:ℝ))*totalRatio t
  calc
    _ ≤ (t.descFactorial 6:ℝ)*(((b+10).descFactorial 4:ℝ)*
        ((D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ)))*subgroupCount t /
        subgroupCountBenchmark (b+10)) := by
      rw [hfactor, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      have hweighted :
          (D:ℝ)*(5:ℝ)^(b/5)*subgroupCount t ≤
            (D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ))*subgroupCount t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      calc
        _ ≤ ((t.descFactorial 6:ℝ)*((b+10).descFactorial 4:ℝ))*
            ((D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ))*subgroupCount t) :=
          mul_le_mul_of_nonneg_left hweighted (by positivity)
        _ = _ := by ring
    _ ≤ (t:ℝ)^6*(K*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ))*totalRatio t) :=
      mul_le_mul hdesc hb' (div_nonneg (by positivity) (subgroupCountBenchmark_pos _).le)
        (by positivity)
    _ = K*((t:ℝ)^6*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ)))*totalRatio t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
      (familyRatio_nonneg ..)

/-- A ten-point comparison with a six-label quotient and a five-character
lift bound gives an exponential forward row in both ambient parities. -/
theorem ten_six_weighted_comparison_forward_row
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hpoint⟩ := ten_six_weighted_pointing_budget D
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 10).eventually hpoint, eventually_ge_atTop 16,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/512) (by norm_num)]
    with n hn hnge hdecay
  let b := n-10
  let t := b+6
  have hnb : b+10 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : totalRatio t ≤ ∑ m ∈ Finset.range n, totalRatio m := by
    apply Finset.single_le_sum (f := totalRatio) (fun m _ => familyRatio_nonneg m _)
    exact Finset.mem_range.mpr (by dsimp [b,t]; omega)
  have hexp : (2:ℝ)^(-(1/128:ℝ)*(t:ℝ)) ≤ (2:ℝ)^(-(3/512:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnt : (3:ℝ)*n ≤ 4*(t:ℝ) := by
      exact_mod_cast (show 3*n ≤ 4*t by dsimp [b,t]; omega)
    linarith
  have hrate : (2:ℝ)^(-(3/512:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    have hsmall : (n:ℝ)*(2:ℝ)^(-(1/512:ℝ)*n) ≤ 1 := by
      have h : (n:ℝ)*(2:ℝ)^(-(1/512:ℝ)*n) ≤ (2:ℝ)^(-(1/1024:ℝ)*n) := by
        have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/512:ℝ)*n))
        rw [mul_assoc,← Real.rpow_add (by norm_num)] at h
        simpa only [Nat.add_zero,Nat.reduceAdd,Nat.cast_one,pow_one,one_mul,
          show (1/512:ℝ)*n/2+-(1/512:ℝ)*n = -(1/1024:ℝ)*n by ring] using h
      exact h.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)))
    apply (le_div_iff₀ hpos).mpr
    rw [show -(3/512:ℝ)*n=-(1/256:ℝ)*n+(-(1/512:ℝ)*n) by ring,
      Real.rpow_add (by norm_num),mul_assoc,mul_comm ((2:ℝ)^(-(1/512:ℝ)*n)) (n:ℝ)]
    exact mul_le_of_le_one_right (by positivity) hsmall
  have hcount := card_ten_six_weighted_comparison b U V D (hcomp b)
  have hq : subgroupFamilyRatio (b+10) (fun H => ∃ u, InducesLocalAction H u U) ≤
      K*(2:ℝ)^(-(1/128:ℝ)*(t:ℝ))*totalRatio t := by
    rw [subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
    push_cast
    exact hn
  rw [hnb] at hq
  apply hq.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

end Erdos1162

/-- info: 'Erdos1162.ten_six_weighted_comparison_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ten_six_weighted_comparison_forward_row
