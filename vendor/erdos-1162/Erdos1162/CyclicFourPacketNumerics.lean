module

public import Erdos1162.BenchmarkPointingSquare
public import Erdos1162.CyclicFourPacketSupports
public import Erdos1162.CyclicFourPowerSubgroups
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.RemainderCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical saving for logarithmic cyclic-four packets

For `n = b + 4a` and `a ≥ 64 (Nat.log 2 n + 1)`, `cyclic_four_packet_ratio_le` bounds the family
ratio of subgroups of `S_n` with a cyclic-four packet of `a` blocks by
`64 · 2^(-a²/4) · totalRatio b`. If `2^k ≤ n`, `cyclic_four_packet_ratio_polynomial` gives the bound
`64 · totalRatio b / (n + 1)^k`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators

namespace Erdos1162

private theorem cyclic_four_packet_price_le (b a : ℕ)
    (ha : 64*(Nat.log 2 (b+4*a)+1) ≤ a) :
    (((b+4*a).descFactorial (4*a) : ℝ) *
        subgroupCountBenchmark b / subgroupCountBenchmark (b+4*a)) *
        (16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2+(a:ℝ)*b/2)) ≤
      64*(2:ℝ)^(-(a:ℝ)^2/4) := by
  let n := b+4*a
  let l := Nat.log 2 n+2
  let z := 2*((n:ℝ)+1)
  have ha' : 64*(Nat.log 2 n+1) ≤ a := ha
  have ha64 : (64:ℝ) ≤ a := by
    exact_mod_cast (show 64 ≤ a by omega)
  have hl : (32:ℝ)*l ≤ a := by
    exact_mod_cast (show 32*l ≤ a by dsimp [l]; omega)
  have hb : (n+1:ℕ) ≤ 2^(Nat.log 2 n+1) :=
    Nat.succ_le_iff.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  have hzN : 2*(n+1) ≤ 2^l := by
    dsimp [l]
    rw [show Nat.log 2 n+2 = (Nat.log 2 n+1)+1 by omega,pow_succ,mul_comm]
    exact Nat.mul_le_mul_right 2 hb
  have hz : z ≤ (2:ℝ)^l := by dsimp [z]; exact_mod_cast hzN
  have haz : (a:ℝ)+1 ≤ z := by
    dsimp [z,n]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
  have hpower : ((a:ℝ)+1)^2*z^(4*a+2) ≤ (2:ℝ)^((l:ℝ)*((4:ℝ)*a+4)) := calc
    _ ≤ z^2*z^(4*a+2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) haz _) (by positivity)
    _ = z^(4*a+4) := by rw [← pow_add,show 2+(4*a+2) = 4*a+4 by omega]
    _ ≤ ((2:ℝ)^l)^(4*a+4) := pow_le_pow_left₀ (by positivity) hz _
    _ = _ := by rw [← pow_mul,← Real.rpow_natCast]; congr 1; push_cast; ring
  have hExp : (l:ℝ)*((4:ℝ)*a+4)-(a:ℝ)^2/2+(a:ℝ)/2+1/4 ≤ -(a:ℝ)^2/4 := by
    have h := mul_le_mul_of_nonneg_right hl (show 0≤(a:ℝ)+1 by positivity)
    nlinarith only [h,ha64,sq_nonneg ((a:ℝ)-64)]
  have hpoint := benchmark_pointing_le_with_half_square b (4*a) (2*a) (by omega)
  have hpoint' : (((b+4*a).descFactorial (4*a) : ℝ) *
      subgroupCountBenchmark b / subgroupCountBenchmark (b+4*a)) ≤
        4*z^(4*a+2)*(2:ℝ)^(-(a:ℝ)*b/2-(a:ℝ)^2+(a:ℝ)/2+1/4) := by
    apply hpoint.trans_eq
    let u : ℝ := (((2*a:ℕ):ℝ)+1)/4
    let v : ℝ := -(((2*a:ℕ):ℝ)/4)*(b:ℝ)-(((2*a:ℕ):ℝ)^2)/4
    have he : u+v = -(a:ℝ)*b/2-(a:ℝ)^2+(a:ℝ)/2+1/4 := by
      dsimp [u,v]
      push_cast
      ring
    change 4*(2:ℝ)^u*z^(4*a+2)*(2:ℝ)^v = _
    rw [← he,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring
  apply (mul_le_mul_of_nonneg_right hpoint' (by positivity)).trans
  calc
    _ = 64*(((a:ℝ)+1)^2*z^(4*a+2))*(2:ℝ)^(-(a:ℝ)^2/2+(a:ℝ)/2+1/4) := by
      have he : (2:ℝ)^(-(a:ℝ)*b/2-(a:ℝ)^2+(a:ℝ)/2+1/4) *
          (2:ℝ)^((a:ℝ)^2/2+(a:ℝ)*b/2) =
          (2:ℝ)^(-(a:ℝ)^2/2+(a:ℝ)/2+1/4) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ 64*(2:ℝ)^((l:ℝ)*((4:ℝ)*a+4))*(2:ℝ)^(-(a:ℝ)^2/2+(a:ℝ)/2+1/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by norm_num)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) _) (by norm_num)
      linarith only [hExp]

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- A packet of logarithmic size has a quadratic saving in its number
of blocks after physical placement and exterior character costs. -/
theorem cyclic_four_packet_ratio_le (b a : ℕ) (ha : 64*(Nat.log 2 (b+4*a)+1) ≤ a) :
    subgroupFamilyRatio (b+4*a) (HasCyclicFourPacket b a) ≤
      64*(2:ℝ)^(-(a:ℝ)^2/4)*totalRatio b := by
  let n := b+4*a
  let D : ℝ := (n.descFactorial (4*a):ℝ)
  let S : ℝ := Nat.card (Subgroup (Perm (Fin b)))
  let A : ℝ := Nat.card (Subgroup (MulZMod4Pow a))
  let C : ℝ := (2:ℝ)^((b/2:ℕ)*a)
  let F : ℝ := 16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2+(a:ℝ)*b/2)
  have hcount : (Nat.card {H // HasCyclicFourPacket b a H}:ℝ) ≤ D*(S*A*C) := by
    dsimp [D,S,A,C,n]
    have h := card_cyclic_four_packet_le b a
    rw [← pow_mul] at h
    exact_mod_cast h
  have hA : A ≤ 16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2) :=
    card_subgroups_cyclicFourPower_le a
  have hC : C ≤ (2:ℝ)^((a:ℝ)*b/2) := by
    change (2:ℝ)^(((b/2:ℕ)*a):ℕ) ≤ _
    rw [← Real.rpow_natCast,Nat.cast_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    have hf : ((b/2:ℕ):ℝ) ≤ (b:ℝ)/2 := Nat.cast_div_le
    nlinarith only [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) a)]
  have hF : A*C ≤ F := by
    apply (mul_le_mul hA hC (by dsimp [C]; positivity)
      (by positivity : 0 ≤ 16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2))).trans_eq
    dsimp [F]
    rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  have hBpos := subgroupCountBenchmark_pos n
  have hpos := subgroupCountBenchmark_pos b
  rw [subgroupFamilyRatio]
  calc
    _ ≤ D*(S*(A*C))/subgroupCountBenchmark n :=
      div_le_div_of_nonneg_right (hcount.trans_eq (by rw [mul_assoc S A C])) hBpos.le
    _ ≤ D*(S*F)/subgroupCountBenchmark n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hF (by dsimp [S]; positivity)) (by dsimp [D]; positivity)) hBpos.le
    _ = (D*subgroupCountBenchmark b/subgroupCountBenchmark n*F)*totalRatio b := by
      have hT : totalRatio b = S/subgroupCountBenchmark b := by simp [subgroupFamilyRatio,S]
      rw [hT]
      field_simp [hpos.ne',hBpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (cyclic_four_packet_price_le b a ha) (familyRatio_nonneg b _)

theorem cyclic_four_packet_ratio_polynomial (k b a : ℕ)
    (ha : 64*(Nat.log 2 (b+4*a)+1) ≤ a) (hn : 2^k ≤ b+4*a) :
    subgroupFamilyRatio (b+4*a) (HasCyclicFourPacket b a) ≤
      64/((b+4*a+1:ℕ):ℝ)^k*totalRatio b := by
  let n := b+4*a
  let l := Nat.log 2 n+1
  have hka : k ≤ a := (Nat.le_log_of_pow_le (by decide) hn).trans (by omega)
  have hla : (64:ℝ)*l ≤ a := by exact_mod_cast ha
  have hkr : (k:ℝ) ≤ a := by exact_mod_cast hka
  have hlp : ((n+1:ℕ):ℝ) ≤ (2:ℝ)^l := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.lt_pow_succ_log_self (by decide) n))
  have hpow : (((n+1:ℕ):ℝ)^k) ≤ (2:ℝ)^((a:ℝ)^2/4) := calc
    _ ≤ ((2:ℝ)^l)^k := pow_le_pow_left₀ (by positivity) hlp k
    _ = (2:ℝ)^((l:ℝ)*k) := by rw [← pow_mul,← Real.rpow_natCast,Nat.cast_mul]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h := mul_le_mul hkr (show (l:ℝ) ≤ (a:ℝ)/4 by linarith only [hla,Nat.cast_nonneg (α := ℝ) l])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith only [h]
  have hdecay : (2:ℝ)^(-(a:ℝ)^2/4) ≤ 1/(((n+1:ℕ):ℝ)^k) := by
    rw [show -(a:ℝ)^2/4 = -((a:ℝ)^2/4) by ring,Real.rpow_neg (by norm_num),one_div]
    exact inv_anti₀ (by positivity) hpow
  exact (cyclic_four_packet_ratio_le b a ha).trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hdecay (by norm_num)).trans_eq (by dsimp [n]; ring))
      (familyRatio_nonneg b _))

/-- info: 'Erdos1162.cyclic_four_packet_ratio_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cyclic_four_packet_ratio_polynomial

end Erdos1162
