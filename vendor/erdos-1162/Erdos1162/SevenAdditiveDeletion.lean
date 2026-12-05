module

public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.RemainderCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward row from an additive seven-point comparison

Suppose `U ≤ S_7` admits `V ≤ S_5` and `D` with
`|OrbitQuotientMap J U| ≤ D 7^⌊b/7⌋ + |OrbitQuotientMap J V|` for every `b` and `J ≤ S_b`. For all
large `b`, `seven_additive_quotient_comparison_deletion` bounds the family ratio in degree `b + 7`
for subgroups inducing `U` by `K 2^(-b/16)` times the sum of the total ratios at `b` and `b + 5`.
For all large `n`, the forward row has rate `2^(-n/256) / n` for any family satisfying this
comparison memberwise, including the normal-cycle family under that hypothesis.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem seven_count_ratio_eq_total (n : ℕ) :
    (subgroupCount n:ℝ) / subgroupCountBenchmark n = totalRatio n := by
  simp [subgroupFamilyRatio]

private theorem seven_power_floor_le (b : ℕ) :
    (7:ℝ)^(b/7) ≤ (2:ℝ)^((1/2:ℝ)*b) := by
  calc
    _ ≤ ((2:ℝ)^3)^(b/7) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2:ℝ)^((3*(b/7):ℕ):ℝ) := by rw [← pow_mul, Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hNat : 2*(3*(b/7)) ≤ b := by omega
      have hReal : (2:ℝ)*((3*(b/7):ℕ):ℝ) ≤ b := by exact_mod_cast hNat
      linarith

private theorem card_seven_additive_quotient_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 7))) (V : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    Nat.card {H : Subgroup (Perm (Fin (b+7))) // ∃ u, InducesLocalAction H u U} ≤
      (b+7).descFactorial 7 * (D*7^(b/7)*subgroupCount b+subgroupCount (b+5)) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 7 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  simp only [Nat.cast_id]
  rw [mul_comm (subgroupCount b) (D*7^(b/7))]
  exact Nat.add_le_add_left (by simpa using orbitQuotientMap_tail_le b 5 0 0 V) _

private theorem seven_affine_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+7).descFactorial 7:ℝ)*((D:ℝ)*(7:ℝ)^(b/7))*subgroupCount b /
          subgroupCountBenchmark (b+7) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 7 D (1/2) (Nat.cast_nonneg D) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  calc
    _ ≤ ((b+7).descFactorial 7:ℝ)*((D:ℝ)*(2:ℝ)^((1/2:ℝ)*b))*subgroupCount b /
        subgroupCountBenchmark (b+7) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (seven_power_floor_le b)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ K*(2:ℝ)^(-(1/8:ℝ)*b)*totalRatio b := by
      rw [← seven_count_ratio_eq_total]
      norm_num at hb ⊢
      exact hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem seven_comparator_pointing_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+7).descFactorial 7:ℝ)*subgroupCount (b+5) /
          subgroupCountBenchmark (b+7) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio (b+5) := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 2 1 0 (by norm_num) (by norm_num)
  have hshift : Tendsto (fun b : ℕ => b+5) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun b hb => by omega⟩
  refine ⟨K*(6:ℝ)^5,by positivity,?_⟩
  filter_upwards [hshift.eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow 5 5 (c := 1/8) (by norm_num)] with b hb hp
  replace hp : ((b+5:ℕ):ℝ)^5*(2:ℝ)^(-(1/8:ℝ)*b) ≤ ((5+1:ℕ):ℝ)^5*(2:ℝ)^(-((1/8:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*b/2+-(1/8)*b = -((1/8)/2)*b by ring] at h
  have hfactor : ((b+7).descFactorial 7:ℝ) =
      ((b+5).descFactorial 5:ℝ)*((b+7).descFactorial 2:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+7) (show 2 ≤ 7 by decide)).symm
    rw [show b+7-2=b+5 by omega, show (7:ℕ)-2=5 by decide] at h
    exact_mod_cast h
  have hsmall : ((b+7).descFactorial 2:ℝ)*subgroupCount (b+5) /
      subgroupCountBenchmark (b+7) ≤ K*(2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ))*totalRatio (b+5) := by
    rw [← seven_count_ratio_eq_total]
    rw [show b+5+2=b+7 by omega] at hb
    norm_num at hb ⊢
    exact hb
  have hexp : (2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hdesc : ((b+5).descFactorial 5:ℝ) ≤ ((b+5:ℕ):ℝ)^5 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+5) 5
  calc
    _ = ((b+5).descFactorial 5:ℝ)*
        (((b+7).descFactorial 2:ℝ)*subgroupCount (b+5)/subgroupCountBenchmark (b+7)) := by
      rw [hfactor]
      ring
    _ ≤ ((b+5).descFactorial 5:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ))*totalRatio (b+5)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ K*(((b+5:ℕ):ℝ)^5*(2:ℝ)^(-(1/8:ℝ)*b))*totalRatio (b+5) := by
      rw [show ((b+5).descFactorial 5:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ))*totalRatio (b+5)) =
        K*(((b+5).descFactorial 5:ℝ)*(2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ)))*totalRatio (b+5) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hexp (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := by
      have hp' : ((b+5:ℕ):ℝ)^5*(2:ℝ)^(-(1/8:ℝ)*b) ≤
          (6:ℝ)^5*(2:ℝ)^(-(1/16:ℝ)*b) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (1/8:ℝ)/2=1/16 by norm_num] using hp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
        (familyRatio_nonneg ..)).trans_eq (by ring)

/-- The affine seven-point count and its five-label quotient charge the exact
predecessor degrees, with an exponential saving for every ambient parity. -/
theorem seven_additive_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 7))) (V : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+7) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*b)*(totalRatio b+totalRatio (b+5)) := by
  obtain ⟨A,hA,hleft⟩ := seven_affine_pointing_budget D
  obtain ⟨B,hB,hright⟩ := seven_comparator_pointing_budget
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb
  have hcount := card_seven_additive_quotient_comparison b U V D (hcomp b)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add, add_div]
  have ha' : ((b+7).descFactorial 7:ℝ)*((D:ℝ)*(7:ℝ)^(b/7)*subgroupCount b) /
        subgroupCountBenchmark (b+7) ≤ A*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b := by
    simpa only [mul_assoc] using ha
  apply (add_le_add ha' hb).trans
  rw [mul_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

/-- The exact additive seven-point comparison gives an exponential forward
row in both parities. -/
theorem seven_additive_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 7))) (V : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := seven_additive_quotient_comparison_deletion U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 7).eventually hrow, eventually_ge_atTop 14,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-7
  have hnb : b+7 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : totalRatio b+totalRatio (b+5) ≤ ∑ m ∈ Finset.range n, totalRatio m := by
    have hsubset : ({b,b+5} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := totalRatio)
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b ≠ b+5)] using hp
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+7) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

/-- Every finite family of literal seven-point actions satisfying the
additive comparison has the same exponential forward rate. -/
theorem seven_additive_quotient_comparison_family_forward_row
    (P : Subgroup (Perm (Fin 7)) → Prop)
    (hcomp : ∀ U, P U → ∃ (V : Subgroup (Perm (Fin 5))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
        D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 7)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V D hcomp using fun U : T => hcomp U.val U.property
  choose K hK hrow using fun U : T =>
    seven_additive_quotient_comparison_forward_row U.val (V U) (D U) (hcomp U)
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

/-- The subgroup induces a transitive seven-point action with a normal
cyclic subgroup of order seven. -/
def HasNormalCycleSevenAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 7)), MulAction.IsPretransitive U (Fin 7) ∧
    (∃ P : Subgroup U, P.Normal ∧ Nat.card P = 7) ∧ ∃ u, InducesLocalAction H u U

/-- A pointwise additive quotient-map bound gives the forward row for every
literal normal-cycle seven-point action. -/
theorem normal_cycle_seven_recurrence_of_comparison
    (hcomp : ∀ U : Subgroup (Perm (Fin 7)), MulAction.IsPretransitive U (Fin 7) →
      ∀ P : Subgroup U, P.Normal → Nat.card P = 7 →
      ∃ (V : Subgroup (Perm (Fin 5))) (D : ℕ),
        ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
          D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasNormalCycleSevenAction ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  let Q (U : Subgroup (Perm (Fin 7))) := MulAction.IsPretransitive U (Fin 7) ∧
    (∃ P : Subgroup U, P.Normal ∧ Nat.card P = 7)
  obtain ⟨K,hK,hrow⟩ := seven_additive_quotient_comparison_family_forward_row Q
    (fun U ⟨hU,P,hP,hs⟩ => hcomp U hU P hP hs)
  refine ⟨K,hK,?_⟩
  filter_upwards [hrow] with n hn
  have hPred : (@HasNormalCycleSevenAction n) =
      (fun H => ∃ U, Q U ∧ ∃ u, InducesLocalAction H u U) := by
    funext H
    apply propext
    simp only [HasNormalCycleSevenAction,Q,and_assoc]
  rwa [hPred]

/-- info: 'Erdos1162.normal_cycle_seven_recurrence_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_cycle_seven_recurrence_of_comparison

/-- info: 'Erdos1162.seven_additive_quotient_comparison_family_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seven_additive_quotient_comparison_family_forward_row

/-- info: 'Erdos1162.seven_additive_quotient_comparison_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seven_additive_quotient_comparison_forward_row

end Erdos1162
