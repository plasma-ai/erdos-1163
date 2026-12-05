module

public import Erdos1162.OddSupportPredecessor
public import Erdos1162.MarkedComparator
import all Erdos1162.MarkedComparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd forward bound from an additive marked predecessor

For an even `w ≥ 2`, `U ≤ S_w` and `v ≤ w`, take `A,D,a ≥ 0` with margin `1/8 ≤ ⌊(w-v)/2⌋/4 - a`,
`odd_polynomial_of_additive_marked_predecessor` assumes that for all large `b` with `b+w` odd the
quotient maps to `U`, summed over all `J ≤ S_b`, are at most `A` times the safe odd support
predecessors of degree `b+w-1` plus `D·2^(ab)` times the subgroups of `S_{b+v}`. With
`EvenRemainderHasPolynomialForwardBounds`, it gives every odd polynomial forward bound for subgroups
inducing `U`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The marked degree-one predecessor pays for the comparator, and the
strictly smaller unmarked degree pays for the weighted exterior error. -/
theorem odd_polynomial_of_additive_marked_predecessor
    {w : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w)))
    (v : ℕ) (hv : v ≤ w) {A D a : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hmargin : 1/8 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (hcomp : ∀ᶠ b : ℕ in atTop, Odd (b+w) →
      (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U) : ℝ)) ≤
        A * Nat.card {H : Subgroup (Perm (Fin (b+(w-1)))) // SafeOddSupportPredecessor H} +
          D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v)))))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let e (m : ℕ) := subgroupFamilyRatio m SafeOddSupportPredecessor
  let q (n : ℕ) := (64*A)*((n+1:ℕ):ℝ)^(w+3)*e (n-1)
  have hq := odd_forward_row_of_even_predecessor totalRatio e q
    (fun n => familyRatio_nonneg n _) (w+3) (64*A) (by positivity)
    (.of_forall fun _ _ => le_rfl) (even_safe_odd_support_predecessor_polynomial heven)
  have hvn : v < w := hv.lt_of_ne (by
    intro heq
    rw [heq,Nat.sub_self] at hmargin
    norm_num at hmargin
    linarith)
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget (w-v) D a hD (by linarith)
  intro k
  obtain ⟨C,hC,hCbound⟩ := hq k
  refine ⟨C+K*(2:ℝ)^(v+k),by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hcomp,
    (tendsto_sub_atTop_nat (w-v)).eventually hcold, eventually_ge_atTop (2*w),hCbound,
    eventually_shifted_pow_le_mul_two_rpow 1 (v+k) (show (0:ℝ) < 1/32 by norm_num)]
    with n hcomp hcold hn hCbound hpoly
  intro ho
  replace hpoly : ((n+1:ℕ):ℝ)^(v+k)*(2:ℝ)^(-(1/32:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(v+k)*(2:ℝ)^(-((1/32:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*n/2+-(1/32)*n = -((1/32)/2)*n by ring] at h
  let b := n-w
  let m := b+(w-1)
  let t := b+v
  have ht : n-(w-v) = t := by dsimp [t,b]; omega
  have hnt : t+(w-v) = n := by dsimp [t,b]; omega
  rw [ht,hnt] at hcold
  have hnb : b+w = n := by dsimp [b]; omega
  have hm : m+1 = n := by dsimp [m]; omega
  have hparity : m%2 = 0 := by
    obtain ⟨r,hr⟩ := hew
    obtain ⟨j,hj⟩ := ho
    omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hdesc : ((b+w).descFactorial w:ℝ) ≤ ((n+1:ℕ):ℝ)^w := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+w) w).trans
      (Nat.pow_le_pow_left (by omega : b+w ≤ n+1) w)
  have hcoefficient :
      subgroupCountBenchmark m / subgroupCountBenchmark (b+w) ≤ 64*((n+1:ℕ):ℝ)^3 := by
    have hbench := benchmark_predecessor_div_le_parity m
    have hmR : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by exact_mod_cast (show m+2=n+1 by omega)
    rw [hm,hparity,hmR] at hbench
    rw [hnb]
    simpa only [Nat.cast_zero,neg_zero,zero_div,zero_mul,Real.rpow_zero,mul_one] using hbench
  have htotal (i : ℕ) : (Nat.card (Subgroup (Perm (Fin i))):ℝ) /
      subgroupCountBenchmark i = totalRatio i := by simp [subgroupFamilyRatio]
  let count (i : ℕ) : ℝ := Nat.card (Subgroup (Perm (Fin i)))
  let B := (2:ℝ)^(-(1/32:ℝ)*n)
  let p := ((n+1:ℕ):ℝ)
  let S := 1+∑ j ∈ Finset.range n,totalRatio j
  have ht_lt : t < n := by dsimp [t]; omega
  have hsum : totalRatio t ≤ S :=
    (Finset.single_le_sum (f := totalRatio) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr ht_lt)).trans (le_add_of_nonneg_left zero_le_one)
  let marked (i : ℕ) : ℝ := Nat.card {H : Subgroup (Perm (Fin i)) // SafeOddSupportPredecessor H}
  have hcount : (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*(A*marked m + D*(2:ℝ)^(a*b)*count t) := by
    apply (show (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J U):ℝ) by
      exact_mod_cast card_subgroups_with_local_action_le_sum b w U).trans
    exact mul_le_mul_of_nonneg_left (hcomp (hnb.symm ▸ ho)) (Nat.cast_nonneg _)
  have hcmp : ((b+w).descFactorial w:ℝ)*(A*marked m) / subgroupCountBenchmark (b+w) ≤ q n := by
    have hfactor : ((b+w).descFactorial w:ℝ)*(A*marked m) / subgroupCountBenchmark (b+w) =
        (((b+w).descFactorial w:ℝ)*(subgroupCountBenchmark m / subgroupCountBenchmark (b+w))*A) *
          e m := by
      dsimp only [e,marked,subgroupFamilyRatio]
      field_simp [(subgroupCountBenchmark_pos m).ne',(subgroupCountBenchmark_pos (b+w)).ne']
    rw [hfactor]
    change _ ≤ (64*A)*p^(w+3)*e (n-1)
    rw [show n-1=m by omega]
    apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg m _)
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hdesc hcoefficient
        (div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le)
        (by positivity)) hA).trans_eq
    dsimp only [p]
    rw [pow_add]
    ring
  have herror : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b))*count t /
      subgroupCountBenchmark (b+w) ≤ K*p^v*B*totalRatio t := by
    have he : (2:ℝ)^(-(((((w-v)/2:ℕ):ℝ)/4-a)/2)*t) ≤ B := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have htHalf : (n:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (show n ≤ 2*t by dsimp [t]; omega)
      nlinarith only [htHalf,mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) t)]
    have hpolyT : (t.descFactorial v:ℝ) ≤ p^v := by
      dsimp only [p]
      exact_mod_cast (Nat.descFactorial_le_pow t v).trans
        (Nat.pow_le_pow_left (by omega : t ≤ n+1) v)
    have hfactor := Nat.descFactorial_mul_descFactorial (n := n) (Nat.sub_le w v)
    rw [ht,show w-(w-v)=v by omega] at hfactor
    have hPow : (2:ℝ)^(a*b) ≤ (2:ℝ)^(a*t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (show b ≤ t by dsimp [t]; omega)) ha)
    have hc' : ((n.descFactorial (w-v):ℝ)*(D*(2:ℝ)^(a*t))*count t) /
        subgroupCountBenchmark n ≤ K*B*totalRatio t := by
      rw [← htotal t]
      exact hcold.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))
    rw [hnb,← hfactor,Nat.cast_mul]
    calc
      _ ≤ (t.descFactorial v:ℝ)*(((n.descFactorial (w-v):ℝ)*(D*(2:ℝ)^(a*t))*count t) /
          subgroupCountBenchmark n) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
        calc
          _ ≤ ((n.descFactorial (w-v):ℝ)*(t.descFactorial v:ℝ))*
              (D*(2:ℝ)^(a*t))*count t := by
            rw [mul_comm (t.descFactorial v:ℝ) (n.descFactorial (w-v):ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hPow hD) (by positivity)) (by dsimp [count]; positivity)
          _ = _ := by ring
      _ ≤ p^v*(K*B*totalRatio t) := mul_le_mul hpolyT hc'
        (div_nonneg (by dsimp [count]; positivity) (subgroupCountBenchmark_pos n).le)
        (by dsimp [p]; positivity)
      _ = _ := by ring
  have hratio : subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
      q n + K*p^v*B*totalRatio t := by
    conv_lhs => rw [← hnb, subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
    rw [mul_add,add_div]
    have herror' : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*count t) /
        subgroupCountBenchmark (b+w) ≤ K*p^v*B*totalRatio t := by
      simpa only [mul_assoc] using herror
    exact add_le_add hcmp herror'
  have hdecay : p^v*B ≤ (2:ℝ)^(v+k)/p^k := by
    apply (le_div_iff₀ (show 0 < p^k by dsimp [p]; positivity)).mpr
    rw [show p^v*B*p^k = p^(v+k)*B by rw [pow_add]; ring]
    have hhalf : (2:ℝ)^(-((1/32:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
    exact hpoly.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply hratio.trans
  calc
    _ ≤ C/p^k*S+(K*((2:ℝ)^(v+k)/p^k))*S := by
      apply add_le_add
      · exact hCbound ho
      · rw [mul_assoc K]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdecay hK) hsum
          (familyRatio_nonneg t _) (by dsimp [p]; positivity)
    _ = _ := by
      change _ = (C+K*(2:ℝ)^(v+k))/p^k*S
      ring

end Erdos1162

/-- info: 'Erdos1162.odd_polynomial_of_additive_marked_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_polynomial_of_additive_marked_predecessor
