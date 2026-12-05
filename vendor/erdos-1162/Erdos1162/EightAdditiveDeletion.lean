module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.OrbitDeletion
public import Erdos1162.RemainderCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive comparison for eight-point local actions

Suppose `U ≤ S₈` satisfies `|OrbitQuotientMap J U| ≤ D 2^(b/2) + E |OrbitQuotientMap J V|` for some
`V ≤ S₆` and every permutation group `J` of degree `b`. Then the subgroups with a marked orbit with
local action `U` have family ratio eventually at most a constant times `2^(-n/256)/n` times the sum
of the total ratios in smaller degrees (`eight_additive_quotient_comparison_forward_row`), and the
same holds for any family of such `U` (`eight_point_additive_recurrence`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem eight_count_ratio_eq_total (n : ℕ) :
    (subgroupCount n:ℝ) / subgroupCountBenchmark n = totalRatio n := by
  simp [subgroupFamilyRatio]

private theorem eight_direct_pointing_budget (D : ℝ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+8).descFactorial 8:ℝ)*(D*(2:ℝ)^((1/2:ℝ)*b)*subgroupCount b) /
        subgroupCountBenchmark (b+8) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 8 D (1/2) hD (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  calc
    _ ≤ K*(2:ℝ)^(-(1/4:ℝ)*b)*totalRatio b := by
      rw [← eight_count_ratio_eq_total]
      norm_num at hb ⊢
      simpa only [mul_assoc] using hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem eight_comparator_pointing_budget (E : ℝ) (hE : 0 ≤ E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+8).descFactorial 8:ℝ)*(E*subgroupCount (b+6)) /
        subgroupCountBenchmark (b+8) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio (b+6) := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 2 E 0 hE (by norm_num)
  have hshift : Tendsto (fun b : ℕ => b+6) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun b hb => by omega⟩
  refine ⟨K*(7:ℝ)^6,by positivity,?_⟩
  filter_upwards [hshift.eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow 6 6 (c := 1/8) (by norm_num)] with b hb hp
  replace hp : ((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b) ≤ ((6+1:ℕ):ℝ)^6*(2:ℝ)^(-((1/8:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*b/2+-(1/8)*b = -((1/8)/2)*b by ring] at h
  have hfactor : ((b+8).descFactorial 8:ℝ) =
      ((b+6).descFactorial 6:ℝ)*((b+8).descFactorial 2:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+8) (show 2 ≤ 8 by decide)).symm
    rw [show b+8-2=b+6 by omega,show (8:ℕ)-2=6 by decide] at h
    exact_mod_cast h
  have hsmall : ((b+8).descFactorial 2:ℝ)*(E*subgroupCount (b+6)) /
      subgroupCountBenchmark (b+8) ≤ K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*totalRatio (b+6) := by
    rw [← eight_count_ratio_eq_total]
    rw [show b+6+2=b+8 by omega] at hb
    norm_num at hb ⊢
    simpa only [mul_assoc] using hb
  have hexp : (2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hdesc : ((b+6).descFactorial 6:ℝ) ≤ ((b+6:ℕ):ℝ)^6 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+6) 6
  calc
    _ = ((b+6).descFactorial 6:ℝ)*
        (((b+8).descFactorial 2:ℝ)*(E*subgroupCount (b+6))/subgroupCountBenchmark (b+8)) := by
      rw [hfactor]
      ring
    _ ≤ ((b+6).descFactorial 6:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*totalRatio (b+6)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ K*(((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b))*totalRatio (b+6) := by
      rw [show ((b+6).descFactorial 6:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*totalRatio (b+6)) =
        K*(((b+6).descFactorial 6:ℝ)*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ)))*totalRatio (b+6) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hexp (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := by
      have hp' : ((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b) ≤
          (7:ℝ)^6*(2:ℝ)^(-(1/16:ℝ)*b) := by
        simpa only [Nat.reduceAdd,Nat.cast_ofNat,show (1/8:ℝ)/2=1/16 by norm_num] using hp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
        (familyRatio_nonneg ..)).trans_eq (by ring)

private theorem eight_additive_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 6)))
    (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      D*(2:ℝ)^((1/2:ℝ)*b)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+8) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*b)*(totalRatio b+totalRatio (b+6)) := by
  classical
  obtain ⟨A,hA,hleft⟩ := eight_direct_pointing_budget D hD
  obtain ⟨B,hB,hright⟩ := eight_comparator_pointing_budget E hE
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb
  have hsum : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
      subgroupCount (b+6) := by
    simpa using orbitQuotientMap_tail_le b 6 0 0 V
  have hcount : (Nat.card {H : Subgroup (Perm (Fin (b+8))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+8).descFactorial 8:ℝ)*
        (D*(2:ℝ)^((1/2:ℝ)*b)*subgroupCount b+E*subgroupCount (b+6)) := by
    apply (Nat.cast_le.mpr (card_subgroups_with_local_action_le_sum b 8 U)).trans
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (Finset.sum_le_sum (fun J _ => hcomp b J)).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum,← Nat.card_eq_fintype_card,mul_comm (subgroupCount b : ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hE)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
  rw [mul_add,add_div]
  apply (add_le_add ha hb).trans
  rw [mul_add,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

/-- The exact additive eight-point comparison gives the exponential
forward row in both ambient parities. -/
theorem eight_additive_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 6)))
    (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      D*(2:ℝ)^((1/2:ℝ)*b)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := eight_additive_quotient_comparison_deletion U V D E hD hE hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 8).eventually hrow,eventually_ge_atTop 16,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-8
  have hnb : b+8 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : totalRatio b+totalRatio (b+6) ≤ ∑ m ∈ Finset.range n, totalRatio m := by
    have hsubset : ({b,b+6} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := totalRatio)
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b ≠ b+6)] using hp
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+8) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

/-- A binary exterior charge and a six-label comparison give the same
forward bound for the finite family of marked eight-point actions. -/
theorem eight_point_additive_recurrence (P : Subgroup (Perm (Fin 8)) → Prop)
    (hP : ∀ U, P U → ∃ (V : Subgroup (Perm (Fin 6))) (D E : ℝ), 0 ≤ D ∧ 0 ≤ E ∧
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((1/2:ℝ)*b)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 8)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V D E hD hE hcomp using fun U : T => hP U.val U.property
  choose K hK hrow using fun U : T =>
    eight_additive_quotient_comparison_forward_row U.val (V U) (D U) (E U)
      (hD U) (hE U) (hcomp U)
  refine ⟨∑ U, K U,Finset.sum_nonneg (fun U _ => hK U),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ U, P U ∧ ∃ u, InducesLocalAction H u U}
  let Rows (U : T) := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : Src) : Σ U : T, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩,H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun H J h =>
    Subtype.ext (congrArg (fun x : Σ U : T, Rows U => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ U, (Nat.card (Rows U):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun U _ => hn U)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

/-- info: 'Erdos1162.eight_point_additive_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eight_point_additive_recurrence

end Erdos1162
