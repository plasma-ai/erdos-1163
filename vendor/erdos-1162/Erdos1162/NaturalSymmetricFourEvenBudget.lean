module

public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.MarkedComparator
public import Erdos1162.SmallPacketOrbitCoverage
import all Erdos1162.MarkedComparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even forward bound for S₄ orbits from a quotient map comparison

`natural_symmetric_four_even_polynomial_of_quotient_maps` shows that if, eventually, the quotient
maps from every `J ≤ S_b` to `S₄` number at most those to `S₃` plus `D·2^(3b/8)`, then even-degree
subgroups with a natural symmetric four-point action satisfy every inverse polynomial forward bound.
The proper-axis comparison uses the preceding odd degree and the additive error uses the exterior
count four degrees earlier.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The proper-axis comparison uses the preceding odd degree, while the
additive error uses the exterior count four degrees earlier. -/
theorem natural_symmetric_four_even_polynomial_of_quotient_maps
    (D : ℝ) (hD : 0 ≤ D)
    (hcomp : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J (⊤ : Subgroup (Perm (Fin 4)))) : ℝ) ≤
        Nat.card (OrbitQuotientMap J (⊤ : Subgroup (Perm (Fin 3)))) +
          D*(2:ℝ)^((3/8:ℝ)*b)) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNaturalSymmetricFourAction H) := by
  classical
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget 4 D (3/8) hD (by norm_num)
  intro k
  refine ⟨(64+K)*(2:ℝ)^(7+k),by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 4).eventually hcomp,
    (tendsto_sub_atTop_nat 4).eventually hcold, eventually_ge_atTop 8,
    eventually_shifted_pow_le_mul_two_rpow 1 (7+k) (show (0:ℝ) < 1/32 by norm_num)]
    with n hcomp hcold hn hpoly
  intro heven
  replace hpoly : ((n+1:ℕ):ℝ)^(7+k)*(2:ℝ)^(-(1/32:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(7+k)*(2:ℝ)^(-((1/32:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*n/2+-(1/32)*n = -((1/32)/2)*n by ring] at h
  let b := n-4
  let m := b+3
  let U : Subgroup (Perm (Fin 4)) := ⊤
  let L : Subgroup (Perm (Fin 3)) := ⊤
  have hnb : b+4 = n := by dsimp [b]; omega
  have hm : m+1 = n := by dsimp [m]; omega
  have hparity : m%2 = 1 := by
    obtain ⟨k,hk⟩ := heven
    omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hdesc : ((b+4).descFactorial 4:ℝ) ≤ ((n+1:ℕ):ℝ)^4 := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+4) 4).trans
      (Nat.pow_le_pow_left (by omega : b+4 ≤ n+1) 4)
  have hcoefficient :
      subgroupCountBenchmark m / subgroupCountBenchmark (b+4) ≤
        64*((n+1:ℕ):ℝ)^3*(2:ℝ)^(-(1/32:ℝ)*n) := by
    have hbench := benchmark_predecessor_div_le_parity m
    rw [hm,hparity,Nat.cast_one, ← hnb] at hbench
    rw [hnb] at hbench ⊢
    have hmR : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by exact_mod_cast (show m+2=n+1 by omega)
    rw [hmR] at hbench
    apply hbench.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmn : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show n ≤ m+1 by omega)
    linarith [show (8:ℝ) ≤ n by exact_mod_cast hn]
  have htotal (i : ℕ) : (Nat.card (Subgroup (Perm (Fin i))):ℝ) /
      subgroupCountBenchmark i = totalRatio i := by simp [subgroupFamilyRatio]
  let count (i : ℕ) : ℝ := Nat.card (Subgroup (Perm (Fin i)))
  let B := (2:ℝ)^(-(1/32:ℝ)*n)
  let p := ((n+1:ℕ):ℝ)
  have hsum (i : ℕ) (hi : i < n+1) : totalRatio i ≤ evenForwardSum n :=
    (Finset.single_le_sum (f := totalRatio) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_left zero_le_one)
  have hcount : (Nat.card {H : Subgroup (Perm (Fin (b+4))) //
      HasNaturalSymmetricFourAction H}:ℝ) ≤
        ((b+4).descFactorial 4:ℝ)*(count m + D*(2:ℝ)^((3/8:ℝ)*b)*count b) := by
    let u : Fin 3 ↪ Fin m := Fin.castLEEmb (Nat.le_add_left _ _)
    have hL : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J L):ℝ)) ≤ count m := by
      rw [← Nat.cast_sum, ← card_inducesLocalAction u L]
      dsimp only [count]
      exact_mod_cast (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective :
        Nat.card {H // InducesLocalAction H u L} ≤ Nat.card (Subgroup (Perm (Fin m))))
    apply (show (Nat.card {H : Subgroup (Perm (Fin (b+4))) //
      HasNaturalSymmetricFourAction H}:ℝ) ≤
      ((b+4).descFactorial 4:ℝ)*∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J U):ℝ) by
      exact_mod_cast card_subgroups_with_local_action_le_sum b 4 U).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ J : Subgroup (Perm (Fin b)),
          ((Nat.card (OrbitQuotientMap J L):ℝ) + D*(2:ℝ)^((3/8:ℝ)*b)) :=
        Finset.sum_le_sum (fun J _ => hcomp J)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, mul_comm (count b)]
        exact add_le_add hL le_rfl
  have hcmp : ((b+4).descFactorial 4:ℝ)*count m / subgroupCountBenchmark (b+4) ≤
      64*p^7*B*totalRatio m := by
    have hfactor : ((b+4).descFactorial 4:ℝ)*count m / subgroupCountBenchmark (b+4) =
        (((b+4).descFactorial 4:ℝ)*(subgroupCountBenchmark m / subgroupCountBenchmark (b+4))) *
          totalRatio m := by
      rw [← htotal m]
      dsimp only [count]
      field_simp [(subgroupCountBenchmark_pos m).ne',(subgroupCountBenchmark_pos (b+4)).ne']
    rw [hfactor]
    apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg m _)
    apply (mul_le_mul hdesc hcoefficient
      (div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le) (by positivity)).trans_eq
    dsimp only [p,B]
    ring
  have herror : ((b+4).descFactorial 4:ℝ)*(D*(2:ℝ)^((3/8:ℝ)*b))*count b /
      subgroupCountBenchmark (b+4) ≤ K*B*totalRatio b := by
    have he : (2:ℝ)^(-(1/16:ℝ)*b) ≤ B := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
    apply (show ((b+4).descFactorial 4:ℝ)*(D*(2:ℝ)^((3/8:ℝ)*b))*count b /
        subgroupCountBenchmark (b+4) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b by
      rw [← htotal b]
      simpa only [count,show -((((4/2:ℕ):ℝ)/4-3/8)/2) = -(1/16:ℝ) by norm_num]
        using hcold).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK) (familyRatio_nonneg b _)
  have hratio : subgroupFamilyRatio n HasNaturalSymmetricFourAction ≤
      (64+K)*(p^7*B)*evenForwardSum n := by
    conv_lhs => rw [← hnb, subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
    rw [mul_add,add_div,← mul_assoc ((b+4).descFactorial 4:ℝ)]
    apply (add_le_add
      (hcmp.trans (mul_le_mul_of_nonneg_left (hsum m (by omega)) (by positivity)))
      (herror.trans (mul_le_mul_of_nonneg_left (hsum b (by omega)) (by positivity)))).trans
    have hp : 1 ≤ p^7 := one_le_pow₀ (by dsimp [p]; exact_mod_cast (show 1 ≤ n+1 by omega))
    calc
      _ ≤ 64*p^7*B*evenForwardSum n + K*p^7*B*evenForwardSum n := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hp) (by dsimp [B]; positivity))
          (zero_le_one.trans (one_le_evenForwardSum n))
      _ = _ := by ring
  have hdecay : p^7*B ≤ (2:ℝ)^(7+k)/p^k := by
    apply (le_div_iff₀ (show 0 < p^k by dsimp [p]; positivity)).mpr
    rw [show p^7*B*p^k = p^(7+k)*B by rw [pow_add]; ring]
    have hhalf : (2:ℝ)^(-((1/32:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
    exact hpoly.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply hratio.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (by positivity))
    ((one_le_evenForwardSum n).trans' zero_le_one)

end Erdos1162

/-- info: 'Erdos1162.natural_symmetric_four_even_polynomial_of_quotient_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.natural_symmetric_four_even_polynomial_of_quotient_maps
