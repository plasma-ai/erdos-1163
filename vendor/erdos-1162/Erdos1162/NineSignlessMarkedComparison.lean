module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.JointCharacterBudget
public import Erdos1162.OrbitDeletion
public import Erdos1162.OrbitFibreMoment
public import Erdos1162.RemainderCount

/-!
# Marked deletion for signless nine-point comparisons

Fix `U ≤ S₉`, `V ≤ S₃` and `D` such that every `J ≤ S_b` has at most `D·3^⌊b/3⌋` times as many
quotient maps to `U` as to `V`. For all large `b`, `nine_signless_quotient_comparison_deletion`
bounds the family ratio for subgroups inducing `U` in degree `b+9` by `K·2^(-b/64)` times the total
ratio in degree `b+3`. `nine_signless_quotient_comparison_forward_row` and
`nine_signless_quotient_comparison_family_forward_row` give exponential forward bounds in both
parities.
-/

public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem nine_ternary_power_le (b : ℕ) :
    (3:ℝ)^(b/3) ≤ (2:ℝ)^((8/15:ℝ)*b) := by
  have h : (3^(b/3):ℕ)^3 ≤ 3^b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le h

private theorem nine_signless_placement_le :
    ∀ᶠ b : ℕ in atTop,
      ((b+9).descFactorial 9:ℝ)*(2:ℝ)^((8/15:ℝ)*b) ≤
        ((b+9).descFactorial 6:ℝ)*(4:ℝ)^3*(2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 3 3
    (c := 2/15) (by norm_num)] with b hpoly
  replace hpoly : ((b+3:ℕ):ℝ)^3*(2:ℝ)^(-(2/15:ℝ)*b) ≤
      ((3+1:ℕ):ℝ)^3*(2:ℝ)^(-((2/15:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(2/15:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (2/15:ℝ)*b/2+-(2/15)*b = -((2/15)/2)*b by ring] at h
  have hdesc : ((b+3).descFactorial 3:ℝ) ≤ ((b+3:ℕ):ℝ)^3 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+3) 3
  have hscale : (2:ℝ)^(-((2/15:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+3).descFactorial 3:ℝ)*(2:ℝ)^(-(2/15:ℝ)*b) ≤ (4:ℝ)^3 := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    rw [show (((3+1:ℕ):ℝ)) = 4 by norm_num] at hpoly
    apply hpoly.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (4:ℝ)^3)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+9) (show 6 ≤ 9 by decide)
  rw [show b+9-6 = b+3 by omega, show (9:ℕ)-6 = 3 by decide] at hfactor
  have hshift : (2:ℝ)^((2/3:ℝ)*b) ≤ (2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b 3) (by positivity)
  have hsplit : (2:ℝ)^((8/15:ℝ)*b) =
      (2:ℝ)^(-(2/15:ℝ)*b)*(2:ℝ)^((2/3:ℝ)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+9).descFactorial 6:ℝ)*
        (((b+3).descFactorial 3:ℝ)*(2:ℝ)^(-(2/15:ℝ)*b))*(2:ℝ)^((2/3:ℝ)*b) := by
      rw [← hfactor,Nat.cast_mul,hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

/-- The literal three-label quotient pays for the marked nine-point action
through the degree six below the ambient degree. -/
theorem nine_signless_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 3))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio (b+3) := by
  classical
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 6 ((D:ℝ)*(4:ℝ)^3) (2/3)
    (by positivity) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [nine_signless_placement_le, (tendsto_add_atTop_nat 3).eventually hbudget]
    with b hplacement hbudget
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have hsum : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U)) ≤
      (D*3^(b/3))*subgroupCount (b+3) := by
    apply (Finset.sum_le_sum (fun J _ => hcomp b J)).trans
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (by simpa using orbitQuotientMap_tail_le b 3 0 0 V)
  have hcount := (card_subgroups_with_local_action_le_sum b 9 U).trans
    (Nat.mul_le_mul_left _ hsum)
  have hbudget' : ((b+9).descFactorial 6:ℝ)*((D:ℝ)*(4:ℝ)^3*
        (2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)))*subgroupCount (b+3) /
        subgroupCountBenchmark (b+9) ≤
      K*(2:ℝ)^(-(1/24:ℝ)*((b+3:ℕ):ℝ))*totalRatio (b+3) := by
    simpa only [show b+3+6 = b+9 by omega,
      show ((((6/2:ℕ):ℝ)/4-2/3)/2) = 1/24 by norm_num,subgroupFamilyRatio,
      Nat.card_subtype_true] using hbudget
  have hexp : (2:ℝ)^(-(1/24:ℝ)*((b+3:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) b]
  have hn := subgroupCountBenchmark_pos (b+9)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) hn.le).trans
  push_cast
  calc
    _ ≤ ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*subgroupCount (b+3)) /
        subgroupCountBenchmark (b+9) := by
      apply div_le_div_of_nonneg_right _ hn.le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nine_ternary_power_le b)
          (by positivity)) (by positivity)) (by positivity)
    _ = ((((b+9).descFactorial 9:ℝ)*(2:ℝ)^((8/15:ℝ)*b))*D)*subgroupCount (b+3) /
        subgroupCountBenchmark (b+9) := by congr 1; ac_rfl
    _ ≤ ((((b+9).descFactorial 6:ℝ)*(4:ℝ)^3*(2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)))*D)*subgroupCount (b+3) /
        subgroupCountBenchmark (b+9) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement (by positivity))
          (by positivity)) hn.le
    _ = ((b+9).descFactorial 6:ℝ)*((D:ℝ)*(4:ℝ)^3*
        (2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)))*subgroupCount (b+3) /
        subgroupCountBenchmark (b+9) := by congr 1; ac_rfl
    _ ≤ _ := hbudget'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hK) (familyRatio_nonneg ..))

/-- The comparison supplies an exponentially small forward row in both
ambient parities for each literal marked action. -/
theorem nine_signless_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 3))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := nine_signless_quotient_comparison_deletion U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 9).eventually hrow, eventually_ge_atTop 18,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-9
  have hnb : b+9 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : totalRatio (b+3) ≤ ∑ m ∈ Finset.range n, totalRatio m :=
    Finset.single_le_sum (f := totalRatio) (fun m _ => familyRatio_nonneg m _)
      (Finset.mem_range.mpr (by omega))
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast (show n ≤ 2*b by omega)]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

/-- Sum the marked forward rows over a finite menu of literal nine-point actions. -/
theorem nine_signless_quotient_comparison_family_forward_row
    (P : Subgroup (Perm (Fin 9)) → Prop)
    (hcomp : ∀ U, P U → ∃ (V : Subgroup (Perm (Fin 3))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 9)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V D hcomp using fun U : T => hcomp U.val U.property
  choose K hK hrow using fun U : T =>
    nine_signless_quotient_comparison_forward_row U.val (V U) (D U) (hcomp U)
  refine ⟨∑ U, K U,Finset.sum_nonneg (fun U _ => hK U),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ U, P U ∧ ∃ u, InducesLocalAction H u U}
  let Rows (U : T) := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : Src) : Σ U : T, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩,H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun _ _ h =>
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

/-- info: 'Erdos1162.nine_signless_quotient_comparison_family_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_signless_quotient_comparison_family_forward_row

end Erdos1162
