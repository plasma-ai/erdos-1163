module

public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.RemainderCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward row from an additive ten-point comparison

Given `|OrbitQuotientMap J U| ≤ D 2^b + |OrbitQuotientMap J V|` for `U ≤ S_10`, `V ≤ S_8` and every
`J ≤ S_b`, `ten_additive_quotient_comparison_deletion` bounds, for all large `b`, the family ratio
of subgroups inducing `U` in degree `b + 10` by `K 2^(-b/16)` times the sum of the total ratios in
degrees `b` and `b + 8`. `ten_additive_quotient_comparison_forward_row` turns this into the forward
row with rate `2^(-n/256) / n` for all large `n`, in both ambient parities.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem ten_count_ratio_eq_total (n : ℕ) :
    (subgroupCount n:ℝ) / subgroupCountBenchmark n = totalRatio n := by
  simp [subgroupFamilyRatio]

private theorem card_ten_additive_quotient_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 8))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*2^b+Nat.card (OrbitQuotientMap J V)) :
    Nat.card {H : Subgroup (Perm (Fin (b+10))) // ∃ u, InducesLocalAction H u U} ≤
      (b+10).descFactorial 10 * (D*2^b*subgroupCount b+subgroupCount (b+8)) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 10 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  simp only [Nat.cast_id]
  rw [mul_comm (subgroupCount b) (D*2^b)]
  exact Nat.add_le_add_left (by simpa using orbitQuotientMap_tail_le b 8 0 0 V) _

private theorem ten_affine_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+10).descFactorial 10:ℝ)*((D:ℝ)*(2:ℝ)^b)*subgroupCount b /
          subgroupCountBenchmark (b+10) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 10 D 1 (Nat.cast_nonneg D) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  have hb' : ((b+10).descFactorial 10:ℝ)*((D:ℝ)*(2:ℝ)^b)*subgroupCount b /
      subgroupCountBenchmark (b+10) ≤ K*(2:ℝ)^(-(1/8:ℝ)*b)*totalRatio b := by
    simpa only [ten_count_ratio_eq_total, Nat.reduceDiv, Nat.cast_ofNat, one_mul,
      Real.rpow_natCast, show -(((5 : ℝ)/4-1)/2) = -(1/8) by norm_num] using hb
  apply hb'.trans
  apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem ten_comparator_pointing_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+10).descFactorial 10:ℝ)*subgroupCount (b+8) /
          subgroupCountBenchmark (b+10) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio (b+8) := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 2 1 0 (by norm_num) (by norm_num)
  have hshift : Tendsto (fun b : ℕ => b+8) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun b hb => by omega⟩
  refine ⟨K*(9:ℝ)^8,by positivity,?_⟩
  filter_upwards [hshift.eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow 8 8 (c := 1/8) (by norm_num)] with b hb hp
  replace hp : ((b+8:ℕ):ℝ)^8*(2:ℝ)^(-(1/8:ℝ)*b) ≤ ((8+1:ℕ):ℝ)^8*(2:ℝ)^(-((1/8:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*b/2+-(1/8)*b = -((1/8)/2)*b by ring] at h
  have hfactor : ((b+10).descFactorial 10:ℝ) =
      ((b+8).descFactorial 8:ℝ)*((b+10).descFactorial 2:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+10) (show 2 ≤ 10 by decide)).symm
    rw [show b+10-2=b+8 by omega, show (10:ℕ)-2=8 by decide] at h
    exact_mod_cast h
  have hsmall : ((b+10).descFactorial 2:ℝ)*subgroupCount (b+8) /
      subgroupCountBenchmark (b+10) ≤ K*(2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ))*totalRatio (b+8) := by
    rw [← ten_count_ratio_eq_total]
    rw [show b+8+2=b+10 by omega] at hb
    norm_num at hb ⊢
    exact hb
  have hexp : (2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hdesc : ((b+8).descFactorial 8:ℝ) ≤ ((b+8:ℕ):ℝ)^8 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+8) 8
  calc
    _ = ((b+8).descFactorial 8:ℝ)*
        (((b+10).descFactorial 2:ℝ)*subgroupCount (b+8)/subgroupCountBenchmark (b+10)) := by
      rw [hfactor]
      ring
    _ ≤ ((b+8).descFactorial 8:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ))*totalRatio (b+8)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ K*(((b+8:ℕ):ℝ)^8*(2:ℝ)^(-(1/8:ℝ)*b))*totalRatio (b+8) := by
      rw [show ((b+8).descFactorial 8:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ))*totalRatio (b+8)) =
        K*(((b+8).descFactorial 8:ℝ)*(2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ)))*totalRatio (b+8) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hexp (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := by
      have hp' : ((b+8:ℕ):ℝ)^8*(2:ℝ)^(-(1/8:ℝ)*b) ≤
          (9:ℝ)^8*(2:ℝ)^(-(1/16:ℝ)*b) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (1/8:ℝ)/2=1/16 by norm_num] using hp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
        (familyRatio_nonneg ..)).trans_eq (by ring)

/-- The affine ten-point count and its eight-label quotient charge the exact
predecessor degrees, with an exponential saving for every ambient parity. -/
theorem ten_additive_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 8))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*2^b+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+10) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*b)*(totalRatio b+totalRatio (b+8)) := by
  obtain ⟨A,hA,hleft⟩ := ten_affine_pointing_budget D
  obtain ⟨B,hB,hright⟩ := ten_comparator_pointing_budget
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb
  have hcount := card_ten_additive_quotient_comparison b U V D (hcomp b)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add, add_div]
  have ha' : ((b+10).descFactorial 10:ℝ)*((D:ℝ)*(2:ℝ)^b*subgroupCount b) /
        subgroupCountBenchmark (b+10) ≤ A*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b := by
    simpa only [mul_assoc] using ha
  apply (add_le_add ha' hb).trans
  rw [mul_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

/-- The exact additive ten-point comparison gives an exponential forward
row in both parities. -/
theorem ten_additive_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 8))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*2^b+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := ten_additive_quotient_comparison_deletion U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 10).eventually hrow, eventually_ge_atTop 20,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-10
  have hnb : b+10 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : totalRatio b+totalRatio (b+8) ≤ ∑ m ∈ Finset.range n, totalRatio m := by
    have hsubset : ({b,b+8} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := totalRatio)
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b ≠ b+8)] using hp
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+10) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

end Erdos1162

/-- info: 'Erdos1162.ten_additive_quotient_comparison_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ten_additive_quotient_comparison_forward_row
