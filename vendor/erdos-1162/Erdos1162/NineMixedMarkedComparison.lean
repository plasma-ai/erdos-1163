module

public import Erdos1162.JointCharacterBudget
public import Erdos1162.OrbitDeletion
public import Erdos1162.OrbitFibreMoment
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.RemainderCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marked deletion for additive nine-point comparisons

Fix `U ≤ S₉`, `V ≤ S₆` and `D` such that for every `J ≤ S_b` the number of quotient maps to `U` is
at most the number to `V` plus `D·3^⌊b/3⌋`. For all large `b`,
`nine_additive_quotient_comparison_deletion` bounds the family ratio for subgroups inducing `U` in
degree `b+9` by `K·2^(-b/16)` times the sum of the total ratios in degrees `b` and `b+6`. The
individual and finite-family forward bounds hold in both parities.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem nine_count_ratio_eq_total (n : ℕ) :
    (subgroupCount n:ℝ) / subgroupCountBenchmark n = totalRatio n := by
  simp [subgroupFamilyRatio]

private theorem nine_mixed_ternary_power_le (b : ℕ) :
    (3:ℝ)^(b/3) ≤ (2:ℝ)^((8/15:ℝ)*b) := by
  have h : (3^(b/3):ℕ)^3 ≤ 3^b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le h

private theorem card_nine_additive_quotient_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitQuotientMap J V)+D*3^(b/3)) :
    Nat.card {H : Subgroup (Perm (Fin (b+9))) // ∃ u, InducesLocalAction H u U} ≤
      (b+9).descFactorial 9 * (D*3^(b/3)*subgroupCount b+subgroupCount (b+6)) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 9 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => (hcomp J).trans_eq (add_comm _ _))).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  simp only [Nat.cast_id]
  rw [mul_comm (subgroupCount b) (D*3^(b/3))]
  exact Nat.add_le_add_left (by simpa using orbitQuotientMap_tail_le b 6 0 0 V) _

private theorem nine_affine_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(3:ℝ)^(b/3))*subgroupCount b /
          subgroupCountBenchmark (b+9) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 9 D (8/15) (Nat.cast_nonneg D) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  calc
    _ ≤ ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b))*subgroupCount b /
        subgroupCountBenchmark (b+9) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (nine_mixed_ternary_power_le b)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ K*(2:ℝ)^(-(7/30:ℝ)*b)*totalRatio b := by
      rw [← nine_count_ratio_eq_total]
      norm_num at hb ⊢
      exact hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem nine_comparator_pointing_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+9).descFactorial 9:ℝ)*subgroupCount (b+6) /
          subgroupCountBenchmark (b+9) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio (b+6) := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 3 1 0 (by norm_num) (by norm_num)
  refine ⟨K*(7:ℝ)^6,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 6).eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow 6 6 (c := 1/8) (by norm_num)] with b hb hp
  replace hp : ((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b) ≤ ((6+1:ℕ):ℝ)^6*(2:ℝ)^(-((1/8:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*b/2+-(1/8)*b = -((1/8)/2)*b by ring] at h
  have hfactor : ((b+9).descFactorial 9:ℝ) =
      ((b+6).descFactorial 6:ℝ)*((b+9).descFactorial 3:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+9) (show 3 ≤ 9 by decide)).symm
    rw [show b+9-3=b+6 by omega, show (9:ℕ)-3=6 by decide] at h
    exact_mod_cast h
  have hsmall : ((b+9).descFactorial 3:ℝ)*subgroupCount (b+6) /
      subgroupCountBenchmark (b+9) ≤ K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*totalRatio (b+6) := by
    rw [← nine_count_ratio_eq_total]
    rw [show b+6+3=b+9 by omega] at hb
    norm_num at hb ⊢
    exact hb
  have hexp : (2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hdesc : ((b+6).descFactorial 6:ℝ) ≤ ((b+6:ℕ):ℝ)^6 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+6) 6
  calc
    _ = ((b+6).descFactorial 6:ℝ)*
        (((b+9).descFactorial 3:ℝ)*subgroupCount (b+6)/subgroupCountBenchmark (b+9)) := by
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
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (1/8:ℝ)/2=1/16 by norm_num] using hp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
        (familyRatio_nonneg ..)).trans_eq (by ring)

/-- The ternary term and the six-label quotient charge the two exact
predecessor counts with an exponential saving in both ambient parities. -/
theorem nine_additive_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitQuotientMap J V)+D*3^(b/3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*b)*(totalRatio b+totalRatio (b+6)) := by
  obtain ⟨A,hA,hleft⟩ := nine_affine_pointing_budget D
  obtain ⟨B,hB,hright⟩ := nine_comparator_pointing_budget
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb
  have hcount := card_nine_additive_quotient_comparison b U V D (hcomp b)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add, add_div]
  have ha' : ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(3:ℝ)^(b/3)*subgroupCount b) /
        subgroupCountBenchmark (b+9) ≤ A*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b := by
    simpa only [mul_assoc] using ha
  apply (add_le_add ha' hb).trans
  rw [mul_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

/-- The exact additive nine-point comparison gives an exponential forward
row in both parities. -/
theorem nine_additive_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitQuotientMap J V)+D*3^(b/3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := nine_additive_quotient_comparison_deletion U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 9).eventually hrow, eventually_ge_atTop 18,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-9
  have hnb : b+9 = n := by dsimp [b]; omega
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
  change subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

/-- Every finite family of literal nine-point actions satisfying the
additive comparison has the same exponential forward rate. -/
theorem nine_additive_quotient_comparison_family_forward_row
    (P : Subgroup (Perm (Fin 9)) → Prop)
    (hcomp : ∀ U, P U → ∃ (V : Subgroup (Perm (Fin 6))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
        Nat.card (OrbitQuotientMap J V)+D*3^(b/3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 9)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V D hcomp using fun U : T => hcomp U.val U.property
  choose K hK hrow using fun U : T =>
    nine_additive_quotient_comparison_forward_row U.val (V U) (D U) (hcomp U)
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

/-- info: 'Erdos1162.nine_additive_quotient_comparison_family_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_additive_quotient_comparison_family_forward_row

end Erdos1162
