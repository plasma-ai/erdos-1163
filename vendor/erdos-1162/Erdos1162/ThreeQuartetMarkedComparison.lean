module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.OrbitDeletion
public import Erdos1162.OrbitFibreMoment
public import Erdos1162.RemainderCount

/-!
# Marked comparison for three quartet blocks

Suppose `U ≤ S_12` and `V ≤ S_6` satisfy
`|OrbitQuotientMap J U| ≤ D 2^((8/15)b) |OrbitQuotientMap J V|` for a fixed `D`, every `b` and every
`J ≤ S_b`. Then `three_quartet_marked_comparison` bounds the family ratio of subgroups of `S_{b+12}`
inducing `U` by `K 2^(-b/64)` times the total ratio in degree `b + 6`, for all sufficiently large
`b` of either parity.
-/

public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

private theorem three_quartet_pointing_ratio_le (b : ℕ) :
    ((b+12).descFactorial 12:ℝ)*subgroupCountBenchmark (b+6)/subgroupCountBenchmark (b+12) ≤
      2048*((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(3/4:ℝ)*b) := by
  have hf := Nat.descFactorial_mul_descFactorial (n := b+12) (show 6 ≤ 12 by decide)
  rw [show b+12-6 = b+6 by omega, show (12:ℕ)-6 = 6 by decide] at hf
  rw [← hf, Nat.cast_mul, mul_assoc, mul_div_assoc]
  have hp := benchmark_pointing_le (b+6) 6
  rw [show b+6+6 = b+12 by omega] at hp
  have hx : ((b+12:ℕ):ℝ)+1 = ((b+13:ℕ):ℝ) := by push_cast; ring
  have hd : ((b+6).descFactorial 6:ℝ) ≤ ((b+13:ℕ):ℝ)^6 := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+6) 6).trans
      (Nat.pow_le_pow_left (show b+6 ≤ b+13 by omega) 6)
  have hpow : (2:ℝ)^(-(3/4:ℝ)*((b+6:ℕ):ℝ)) ≤ (2:ℝ)^(-(3/4:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hp' : ((b+12).descFactorial 6:ℝ)*subgroupCountBenchmark (b+6)/subgroupCountBenchmark (b+12) ≤
      2048*((b+13:ℕ):ℝ)^8*(2:ℝ)^(-(3/4:ℝ)*((b+6:ℕ):ℝ)) := by
    rw [hx, mul_pow] at hp
    norm_num at hp ⊢
    convert hp using 1
    ring
  have hr : 0 ≤ ((b+12).descFactorial 6:ℝ)*subgroupCountBenchmark (b+6)/subgroupCountBenchmark (b+12) :=
    div_nonneg (mul_nonneg (by positivity) (subgroupCountBenchmark_pos _).le) (subgroupCountBenchmark_pos _).le
  calc
    _ ≤ ((b+13:ℕ):ℝ)^6*(2048*((b+13:ℕ):ℝ)^8*(2:ℝ)^(-(3/4:ℝ)*b)) :=
      mul_le_mul hd (hp'.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hr (by positivity)
    _ = _ := by ring

/-- A six-label quotient and fibre charge `8/15` give an unconditional
marked recurrence in both ambient parities. -/
theorem three_quartet_marked_comparison (U : Subgroup (Perm (Fin 12)))
    (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+12) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+6) := by
  classical
  let K : ℝ := 2048*(D:ℝ)*(14:ℝ)^14
  refine ⟨K,by positivity,?_⟩
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 13 14
    (c := 13/60) (by norm_num)] with b hb
  replace hb : ((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(13/60:ℝ)*b) ≤
      ((13+1:ℕ):ℝ)^14*(2:ℝ)^(-((13/60:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(13/60:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (13/60:ℝ)*b/2+-(13/60)*b = -((13/60)/2)*b by ring] at h
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail := orbitQuotientMap_tail_le b 6 0 0 V
  have hsum : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
      Nat.card (Subgroup (Perm (Fin (b+6)))) := by simpa using htail
  have htotal : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U):ℝ)) ≤
      (D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (Subgroup (Perm (Fin (b+6)))) := by
    calc
      _ ≤ ∑ J : Subgroup (Perm (Fin b)), (D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V) :=
        Finset.sum_le_sum (fun J _ => hcomp b J)
      _ = (D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*∑ J : Subgroup (Perm (Fin b)),
          (Nat.card (OrbitQuotientMap J V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+12))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+12).descFactorial 12:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*
        Nat.card (Subgroup (Perm (Fin (b+6))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+12))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+12).descFactorial 12:ℝ)*∑ J : Subgroup (Perm (Fin b)),
          (Nat.card (OrbitQuotientMap J U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_le_sum b 12 U
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hn : 0 < subgroupCountBenchmark (b+12) := subgroupCountBenchmark_pos _
  have hp : 0 < subgroupCountBenchmark (b+6) := subgroupCountBenchmark_pos _
  have hx : (2:ℝ)^(-(13/120:ℝ)*b) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [Nat.cast_nonneg (α := ℝ) b]
  rw [subgroupFamilyRatio]
  calc
    _ ≤ ((b+12).descFactorial 12:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*
        Nat.card (Subgroup (Perm (Fin (b+6)))))/subgroupCountBenchmark (b+12) :=
      div_le_div_of_nonneg_right hmark hn.le
    _ = (((b+12).descFactorial 12:ℝ)*subgroupCountBenchmark (b+6)/subgroupCountBenchmark (b+12))*
        ((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b))*ordinaryRatio (b+6) := by
      field_simp [hp.ne']
    _ ≤ (2048*((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(3/4:ℝ)*b))*
        ((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b))*ordinaryRatio (b+6) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (three_quartet_pointing_ratio_le b)
        (by positivity)) (by positivity)
    _ = (2048*(D:ℝ))*(((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(13/60:ℝ)*b))*ordinaryRatio (b+6) := by
      rw [show -(13/60:ℝ)*b = -(3/4:ℝ)*b+(8/15:ℝ)*b by ring, Real.rpow_add (by norm_num)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have H : ((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(13/60:ℝ)*b) ≤
          (14:ℝ)^14*(2:ℝ)^(-(1/64:ℝ)*b) := by
        apply (show _ ≤ (14:ℝ)^14*(2:ℝ)^(-(13/120:ℝ)*b) from by
          convert hb using 1
          norm_num).trans
        exact mul_le_mul_of_nonneg_left hx (by positivity)
      simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left H
        (show 0 ≤ 2048*(D:ℝ) by positivity)

end Erdos1162
