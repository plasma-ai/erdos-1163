module

public import Erdos1162.OddSingletonBinaryDeletion
public import Erdos1162.OddZeroDefectPredecessorBudget
import Erdos1162.FixedWidthColdBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgroups with two common fixed points

Defines `HasTwoCommonFixedPoints`: the subgroup fixes two distinct labels.
`card_subgroups_with_two_fixed_points_le` bounds such subgroups of `S_n` by `n(n-1)` times the
number of subgroups of `S_{n-2}`, and for `n ≥ 4` `two_common_fixed_points_predecessor` bounds their
family ratio by `128(n+1)^4·2^(-n/8)` times the total ratio in degree `n-2`.
`odd_two_fixed_points_polynomial` deduces every odd polynomial forward bound.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

/-- The subgroup fixes two distinct labels pointwise. -/
def HasTwoCommonFixedPoints {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ a c : Fin n, a ≠ c ∧ (∀ g : H, g.val a = a) ∧ ∀ g : H, g.val c = c

private theorem card_two_fixed_points_add_two_le (b : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin (b+2))) // HasTwoCommonFixedPoints H} ≤
      (b+2).descFactorial 2 * Nat.card (Subgroup (Perm (Fin b))) := by
  classical
  let A := {H : Subgroup (Perm (Fin (b+2))) // HasTwoCommonFixedPoints H}
  let Code := Fin (b+2) × Fin (b+1) × Subgroup (Perm (Fin b))
  let decode (z : Code) := (z.2.2.map (insertFixedSingleton z.2.1)).map (insertFixedSingleton z.1)
  have cover (H : A) : ∃ z : Code, decode z = H.val := by
    obtain ⟨a,c,hac,ha,hc⟩ := H.property
    obtain ⟨i,hi⟩ := exists_fixedSingletonComplement a c hac.symm
    let J := H.val.comap (insertFixedSingleton a)
    have hJ : J.map (insertFixedSingleton a) = H.val := map_comap_insertFixedSingleton_eq a H.val ha
    have hfix : ∀ g : J, g.val i = i := by
      intro g
      apply (fixedSingletonComplement a).injective
      rw [← insertFixedSingleton_apply_complement a g.val i, hi]
      exact hc ⟨insertFixedSingleton a g.val,g.property⟩
    let K := J.comap (insertFixedSingleton i)
    have hK : K.map (insertFixedSingleton i) = J := map_comap_insertFixedSingleton_eq i J hfix
    refine ⟨(a,i,K),?_⟩
    change (K.map (insertFixedSingleton i)).map (insertFixedSingleton a) = H.val
    rw [hK,hJ]
  have hinj : Function.Injective (fun H : A => (cover H).choose) := by
    intro H J e
    exact Subtype.ext ((cover H).choose_spec.symm.trans ((congrArg decode e).trans (cover J).choose_spec))
  have hplace : (b+2).descFactorial 2 = (b+2)*(b+1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, show b+2-1=b+1 by omega, Nat.mul_comm]
  rw [hplace]
  simpa only [A, Code, Nat.card_prod, Nat.card_fin, Nat.mul_assoc] using Nat.card_le_card_of_injective _ hinj

/-- Deleting two marked fixed points leaves an unrestricted subgroup on the complement. -/
theorem card_subgroups_with_two_fixed_points_le (n : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin n)) // HasTwoCommonFixedPoints H} ≤
      n.descFactorial 2 * Nat.card (Subgroup (Perm (Fin (n-2)))) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨b,rfl⟩ : ∃ b : ℕ, n = b+2 := ⟨n-2,by omega⟩
    rw [Nat.add_sub_cancel]
    exact card_two_fixed_points_add_two_le b
  · let : IsEmpty {H : Subgroup (Perm (Fin n)) // HasTwoCommonFixedPoints H} := ⟨fun H => by
      obtain ⟨a,c,hac,_,_⟩ := H.property
      apply hac
      exact Fin.ext (by omega)⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

private theorem marked_two_fixed_points_benchmark_ratio {n : ℕ} (hn : 4 ≤ n) :
    (n.descFactorial 2 : ℝ) * subgroupCountBenchmark (n-2) / subgroupCountBenchmark n ≤
      128 * ((n+1:ℕ):ℝ)^4 * (2:ℝ)^(-(1/8:ℝ)*n) := by
  let b := n-2
  have hbn : b+2 = n := by dsimp [b]; omega
  have hpoint : (n.descFactorial 2 : ℝ) * subgroupCountBenchmark b / subgroupCountBenchmark n ≤
      (4*(2:ℝ)^(((1:ℝ)+1)/4)) * (2*((n:ℝ)+1))^4 * (2:ℝ)^(-((1:ℝ)/4)*b) := by
    have h := benchmark_pointing_le_of_half_difference b 2 1 (by omega)
    rw [hbn] at h
    simpa only [Nat.reduceAdd,Nat.cast_one] using h
  have hconst : (2:ℝ)^(((1:ℝ)+1)/4) ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hexp : (2:ℝ)^(-((1:ℝ)/4)*b) ≤ (2:ℝ)^(-(1/8:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hb : n ≤ 2*b := by dsimp [b]; omega
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  calc
    _ ≤ _ := hpoint
    _ ≤ (4*2)*(2*((n:ℝ)+1))^4*(2:ℝ)^(-(1/8:ℝ)*n) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (by norm_num))
        (by positivity)) hexp (by positivity) (by positivity)
    _ = _ := by rw [Nat.cast_add,Nat.cast_one]; ring

/-- The count of subgroups with two common fixed points has an exponentially
small coefficient on the ordinary count two degrees below. -/
theorem two_common_fixed_points_predecessor {n : ℕ} (hn : 4 ≤ n) :
    subgroupFamilyRatio n HasTwoCommonFixedPoints ≤
      128 * ((n+1:ℕ):ℝ)^4 * (2:ℝ)^(-(1/8:ℝ)*n) * subgroupFamilyRatio (n-2) (fun _ => True) := by
  let b := n-2
  have hc : (Nat.card {H : Subgroup (Perm (Fin n)) // HasTwoCommonFixedPoints H}:ℝ) ≤
      (n.descFactorial 2:ℝ)*Nat.card (Subgroup (Perm (Fin b))) := by
    exact_mod_cast card_subgroups_with_two_fixed_points_le n
  have htotal : subgroupFamilyRatio b (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b := by
    simp [subgroupFamilyRatio]
  calc
    _ ≤ ((n.descFactorial 2:ℝ)*Nat.card (Subgroup (Perm (Fin b))))/subgroupCountBenchmark n := by
      rw [subgroupFamilyRatio]
      exact div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le
    _ = ((n.descFactorial 2:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark n)*
        subgroupFamilyRatio b (fun _ => True) := by
      rw [htotal]
      field_simp [(subgroupCountBenchmark_pos b).ne',(subgroupCountBenchmark_pos n).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (marked_two_fixed_points_benchmark_ratio hn) (familyRatio_nonneg b _)

/-- Two common fixed points contribute a polynomially small forward row of
any prescribed degree in odd ambient degree. -/
theorem odd_two_fixed_points_polynomial : OddFamilyPolynomialForwardBound (fun _ H => HasTwoCommonFixedPoints H) := by
  intro k
  refine ⟨128*(2:ℝ)^(k+4),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,
    eventually_shifted_pow_le_mul_two_rpow 1 (k+4) (c := 1/8) (by norm_num)]
    with n hn hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^(k+4)*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(k+4)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8)*n = -((1/8)/2)*n by ring] at h
  let t : ℝ := ((n+1:ℕ):ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : (2:ℝ)^(-((1/8:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : t^(k+4)*(2:ℝ)^(-(1/8:ℝ)*n) ≤ (2:ℝ)^(k+4) := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity) hsmall)
    simpa only [t,Nat.reduceAdd,Nat.cast_ofNat] using hpoly
  have hcoeff : 128*t^4*(2:ℝ)^(-(1/8:ℝ)*n) ≤ (128*(2:ℝ)^(k+4))/t^k := by
    apply (le_div_iff₀ (pow_pos ht k)).mpr
    calc
      _ = 128*(t^(k+4)*(2:ℝ)^(-(1/8:ℝ)*n)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  have hsum : subgroupFamilyRatio (n-2) (fun _ => True) ≤
      1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega))
  exact (two_common_fixed_points_predecessor hn).trans
    (mul_le_mul hcoeff hsum (familyRatio_nonneg _ _) (by positivity))

end Erdos1162
