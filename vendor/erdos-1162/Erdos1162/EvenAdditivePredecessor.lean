module

public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.MarkedComparator
public import Erdos1162.OrbitQuotientCover
import all Erdos1162.MarkedComparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even forward bound from an additive predecessor comparison

Let `U ≤ S_w`, `w ≥ 2` and `v ≤ w`. Suppose that for all large `b`, the sum of
`|OrbitQuotientMap J U|` over `J ≤ S_b`, counting surjections onto all quotients of `U` by normal
subgroups, is at most `A |Sub(S_{b+w-1})| + D 2^(ab) |Sub(S_{b+v})|` for nonnegative `A,D,a` with
`⌊(w-v)/2⌋/4 - a ≥ 1/8`. Then the family with marked local action `U` satisfies the even-degree
polynomial forward bound (`even_polynomial_of_additive_predecessor_quotient_comparison`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The comparator uses the preceding odd degree, and the additive error
uses the exterior count below the original support. -/
theorem even_polynomial_of_additive_predecessor_quotient_comparison
    {w : ℕ} (hw : 2 ≤ w) (U : Subgroup (Perm (Fin w))) (v : ℕ) (hv : v ≤ w)
    {A D a : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hmargin : 1/8 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (hcomp : ∀ᶠ b : ℕ in atTop,
      (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U) : ℝ)) ≤
        A * Nat.card (Subgroup (Perm (Fin (b+(w-1))))) +
          D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget (w-v) D a hD (by linarith)
  intro k
  refine ⟨(64*A+K)*(2:ℝ)^(w+3+k),by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hcomp,
    (tendsto_sub_atTop_nat (w-v)).eventually hcold, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 1 (w+3+k) (show (0:ℝ) < 1/32 by norm_num)]
    with n hcomp hcold hn hpoly
  replace hpoly : ((n+1:ℕ):ℝ)^(w+3+k)*(2:ℝ)^(-(1/32:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(w+3+k)*(2:ℝ)^(-((1/32:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*n/2+-(1/32)*n = -((1/32)/2)*n by ring] at h
  intro heven
  let b := n-w
  let m := b+(w-1)
  let t := b+v
  have ht : n-(w-v) = t := by dsimp [t,b]; omega
  have hnt : t+(w-v) = n := by dsimp [t,b]; omega
  rw [ht,hnt] at hcold
  have hnb : b+w = n := by dsimp [b]; omega
  have hm : m+1 = n := by dsimp [m]; omega
  have hparity : m%2 = 1 := by
    obtain ⟨k,hk⟩ := heven
    omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hdesc : ((b+w).descFactorial w:ℝ) ≤ ((n+1:ℕ):ℝ)^w := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+w) w).trans
      (Nat.pow_le_pow_left (by omega : b+w ≤ n+1) w)
  have hcoefficient :
      subgroupCountBenchmark m / subgroupCountBenchmark (b+w) ≤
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
    linarith [show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega)]
  have htotal (i : ℕ) : (Nat.card (Subgroup (Perm (Fin i))):ℝ) /
      subgroupCountBenchmark i = totalRatio i := by simp [subgroupFamilyRatio]
  let count (i : ℕ) : ℝ := Nat.card (Subgroup (Perm (Fin i)))
  let B := (2:ℝ)^(-(1/32:ℝ)*n)
  let p := ((n+1:ℕ):ℝ)
  have hsum (i : ℕ) (hi : i < n+1) : totalRatio i ≤ evenForwardSum n :=
    (Finset.single_le_sum (f := totalRatio) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_left zero_le_one)
  have hcount : (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*(A*count m + D*(2:ℝ)^(a*b)*count t) := by
    apply (show (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J U):ℝ) by
      exact_mod_cast card_subgroups_with_local_action_le_sum b w U).trans
    exact mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)
  have hcmp : ((b+w).descFactorial w:ℝ)*(A*count m) / subgroupCountBenchmark (b+w) ≤
      64*A*p^(w+3)*B*totalRatio m := by
    have hfactor : ((b+w).descFactorial w:ℝ)*(A*count m) / subgroupCountBenchmark (b+w) =
        (((b+w).descFactorial w:ℝ)*(subgroupCountBenchmark m / subgroupCountBenchmark (b+w))*A) *
          totalRatio m := by
      rw [← htotal m]
      dsimp only [count]
      field_simp [(subgroupCountBenchmark_pos m).ne',(subgroupCountBenchmark_pos (b+w)).ne']
    rw [hfactor]
    apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg m _)
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hdesc hcoefficient
        (div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le)
        (by positivity)) hA).trans_eq
    dsimp only [p,B]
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
      (64*A+K)*(p^(w+3)*B)*evenForwardSum n := by
    conv_lhs => rw [← hnb, subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
    rw [mul_add,add_div]
    have herror' : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*count t) /
        subgroupCountBenchmark (b+w) ≤ K*p^v*B*totalRatio t := by
      simpa only [mul_assoc] using herror
    apply (add_le_add
      (hcmp.trans (mul_le_mul_of_nonneg_left (hsum m (by omega)) (by positivity)))
      (herror'.trans (mul_le_mul_of_nonneg_left (hsum t (by omega)) (by positivity)))).trans
    have hp : p^v ≤ p^(w+3) :=
      pow_le_pow_right₀ (by dsimp [p]; exact_mod_cast (show 1 ≤ n+1 by omega)) (by omega)
    calc
      _ ≤ 64*A*p^(w+3)*B*evenForwardSum n + K*p^(w+3)*B*evenForwardSum n := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) (by dsimp [B]; positivity))
          (zero_le_one.trans (one_le_evenForwardSum n))
      _ = _ := by ring
  have hdecay : p^(w+3)*B ≤ (2:ℝ)^(w+3+k)/p^k := by
    apply (le_div_iff₀ (show 0 < p^k by dsimp [p]; positivity)).mpr
    rw [show p^(w+3)*B*p^k = p^(w+3+k)*B by rw [pow_add]; ring]
    have hhalf : (2:ℝ)^(-((1/32:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
    exact hpoly.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply hratio.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (by positivity))
    ((one_le_evenForwardSum n).trans' zero_le_one)

end Erdos1162

/-- info: 'Erdos1162.even_polynomial_of_additive_predecessor_quotient_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_polynomial_of_additive_predecessor_quotient_comparison
