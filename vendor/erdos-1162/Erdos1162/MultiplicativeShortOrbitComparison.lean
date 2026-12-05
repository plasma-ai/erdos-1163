module

public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.OrbitFibreMoment
import Mathlib.Tactic.Ring

/-!
# Forward row from a multiplicative short-orbit comparison

For `v ≤ w`, `D,a ≥ 0` and `c > 0`, `shifted_short_orbit_pointing_budget` pays the marking cost
`D·2^(ab)` and ordered placements with eventual decay `K·2^(-cb/2)` if `2c ≤ ⌊(w-v)/2⌋/4 - a`. For
fixed `U ≤ S_w` and `V ≤ S_v` with `v < w`, suppose every `J ≤ S_b` has at most `D·2^(ab)` times as
many quotient maps to `U` as to `V`. With margin `⌊(w-v)/2⌋/4 - a ≥ 1/16`,
`multiplicative_short_orbit_comparison_forward_row` gives an eventual family ratio bound
`K·2^(-n/256)/n` times the sum of total ratios in smaller degrees.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)
local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))

/-- Marking a short comparator adds a polynomial factor, which can be paid
from the gap in the benchmark for the removed labels. -/
theorem shifted_short_orbit_pointing_budget {w v : ℕ} (hv : v ≤ w)
    (D a c : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hc : 0 < c)
    (hmargin : 2*c ≤ ((((w-v)/2:ℕ):ℝ)/4-a)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b))*subgroupCount (b+v) /
        subgroupCountBenchmark (b+w) ≤ K*(2:ℝ)^(-(c/2)*b)*totalRatio (b+v) := by
  let s := w-v
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget s D a hD (by dsimp [s]; linarith)
  refine ⟨K*((v+1:ℕ):ℝ)^v,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat v).eventually hcold,
    eventually_shifted_pow_le_mul_two_rpow v v hc] with b hb hp
  replace hp : ((b+v:ℕ):ℝ)^v*(2:ℝ)^(-c*b) ≤ ((v+1:ℕ):ℝ)^v*(2:ℝ)^(-(c/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*b/2+-c*b = -(c/2)*b by ring] at h
  have hdegree : b+v+s = b+w := by dsimp [s]; omega
  have hfactor : ((b+w).descFactorial w:ℝ) =
      ((b+v).descFactorial v:ℝ)*((b+w).descFactorial s:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+w) (show s ≤ w by dsimp [s]; omega)).symm
    rw [show b+w-s=b+v by dsimp [s]; omega, show w-s=v by dsimp [s]; omega] at h
    exact_mod_cast h
  have hbR : (b:ℝ) ≤ ((b+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right b v
  have hvalue : (2:ℝ)^(a*b) ≤ (2:ℝ)^(a*((b+v:ℕ):ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hbR ha)
  have hrate : (2:ℝ)^(-((((s/2:ℕ):ℝ)/4-a)/2)*((b+v:ℕ):ℝ)) ≤ (2:ℝ)^(-c*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hs : c ≤ ((((s/2:ℕ):ℝ)/4-a)/2) := by dsimp [s]; linarith
    have h := mul_le_mul hs hbR (Nat.cast_nonneg b) (hc.le.trans hs)
    linarith
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+v:ℕ):ℝ)^v := by
    exact_mod_cast Nat.descFactorial_le_pow (b+v) v
  have htotal : (subgroupCount (b+v):ℝ) / subgroupCountBenchmark (b+v) = totalRatio (b+v) := by
    simp [subgroupFamilyRatio]
  have hbound : ((b+w).descFactorial s:ℝ)*(D*(2:ℝ)^(a*b))*subgroupCount (b+v) /
      subgroupCountBenchmark (b+w) ≤ K*(2:ℝ)^(-c*b)*totalRatio (b+v) := by
    rw [hdegree] at hb
    calc
      _ ≤ ((b+w).descFactorial s:ℝ)*(D*(2:ℝ)^(a*((b+v:ℕ):ℝ)))*subgroupCount (b+v) /
          subgroupCountBenchmark (b+w) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvalue hD) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (subgroupCountBenchmark_pos _).le
      _ ≤ K*(2:ℝ)^(-((((s/2:ℕ):ℝ)/4-a)/2)*((b+v:ℕ):ℝ))*
          ((subgroupCount (b+v):ℝ) / subgroupCountBenchmark (b+v)) := hb
      _ = K*(2:ℝ)^(-((((s/2:ℕ):ℝ)/4-a)/2)*((b+v:ℕ):ℝ))*totalRatio (b+v) := by rw [htotal]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hK) (familyRatio_nonneg ..)
  calc
    _ = ((b+v).descFactorial v:ℝ)*(((b+w).descFactorial s:ℝ)*(D*(2:ℝ)^(a*b))*
        subgroupCount (b+v)/subgroupCountBenchmark (b+w)) := by rw [hfactor]; ring
    _ ≤ ((b+v).descFactorial v:ℝ)*(K*(2:ℝ)^(-c*b)*totalRatio (b+v)) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ ≤ K*((((b+v:ℕ):ℝ)^v)*(2:ℝ)^(-c*b))*totalRatio (b+v) := by
      have hnonneg : 0 ≤ K*(2:ℝ)^(-c*b)*totalRatio (b+v) :=
        mul_nonneg (by positivity) (familyRatio_nonneg ..)
      exact (mul_le_mul_of_nonneg_right hdesc hnonneg).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK)
      (familyRatio_nonneg ..)).trans_eq (by ring)

/-- A comparison on fewer labels with a strict weighted margin yields the
forward estimate in both parities, using the earlier comparator degree. -/
theorem multiplicative_short_orbit_comparison_forward_row {w v : ℕ}
    (hv : v < w) (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v)))
    (D a : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/16 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (hcomp : ∀ b (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      D*(2:ℝ)^(a*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨K,hK,hbudget⟩ := shifted_short_orbit_pointing_budget hv.le D a (1/32)
    hD ha (by norm_num) (by linarith)
  have hrow : ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio (b+v) := by
    classical
    filter_upwards [hbudget] with b hb
    have htail : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤ subgroupCount (b+v) := by
      have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
          subgroupCount (b+v) := by
        have h := orbitQuotientMap_tail_le b v 0 0 V
        rw [show b+((0:ℕ)+1)*v=b+v by simp] at h
        simpa only [pow_zero,Nat.zero_le,ite_true,Nat.one_mul] using h
      exact_mod_cast h
    have htotal : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U):ℝ)) ≤
        D*(2:ℝ)^(a*b)*subgroupCount (b+v) := by
      calc
        _ ≤ ∑ J : Subgroup (Perm (Fin b)), D*(2:ℝ)^(a*b)*Nat.card (OrbitQuotientMap J V) :=
          Finset.sum_le_sum (fun J _ => hcomp b J)
        _ = D*(2:ℝ)^(a*b)*∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ) := by
          rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
    have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*subgroupCount (b+v)) := by
      apply (show _ ≤ ((b+w).descFactorial w:ℝ)*∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J U):ℝ) by exact_mod_cast card_subgroups_with_local_action_le_sum b w U).trans
      exact mul_le_mul_of_nonneg_left htotal (by positivity)
    rw [subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hmark (subgroupCountBenchmark_pos _).le).trans
    simpa only [mul_assoc,show (1/32:ℝ)/2=1/64 by norm_num] using hb
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hrow, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0:ℝ) < 1/128 by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  have hnb : b+w = n := by dsimp [b]; omega
  have hbn : b+v < n := by omega
  have hb : n ≤ 2*b := by omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : totalRatio (b+v) ≤ ∑ m ∈ Finset.range n,totalRatio m :=
    Finset.single_le_sum (f := totalRatio) (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr hbn)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

end Erdos1162

/-- info: 'Erdos1162.shifted_short_orbit_pointing_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.shifted_short_orbit_pointing_budget

/-- info: 'Erdos1162.multiplicative_short_orbit_comparison_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.multiplicative_short_orbit_comparison_forward_row
