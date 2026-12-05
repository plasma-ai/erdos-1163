module

public import Erdos1162.LargeOrbitRecurrence
public import Erdos1162.SmallOrbitDeletion

/-!
# Deletion of large supports with small local order

Defines the order threshold `largeOrbitOrderCutoff w = 2^{⌊w/(1024(⌊log₂ w⌋+1))⌋}`. For all large
`w`, subgroups of `S_{b+w}` inducing a group of order at most this cutoff on some `w` labelled
points have family ratio at most `2^{-w(b+w)/256}` times the total ratio at degree `b`
(`large_small_order_orbit_deletion`), and summing over large `w` bounds the family ratio, for all
large `n`, by `2^{-n/256}/n` times the sum of earlier total ratios
(`large_small_order_orbit_recurrence`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- A uniform small-order threshold whose labelled census fits the
large-width deletion budget. -/
def largeOrbitOrderCutoff (w : ℕ) : ℕ :=
  2^(w/(1024*(Nat.log 2 w+1)))

/-- The small-order census and quotient-map estimate yield a uniform row
with the entire support removed. -/
theorem large_small_order_orbit_deletion :
    ∀ᶠ w : ℕ in atTop, ∀ b : ℕ,
      subgroupFamilyRatio (b+w) (HasSmallLocalAction w (largeOrbitOrderCutoff w)) ≤
        (2:ℝ)^(-(w:ℝ)*(b+w)/256)*subgroupFamilyRatio b (fun _ => True) := by
  filter_upwards [large_width_marked_count_ratio] with w hrow
  intro b
  let l := Nat.log 2 w+1
  let k := w/(1024*l)
  let m := l*w*k+k*(b+2*k)
  have hl : w ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1<2) w).le
  have hf : w.factorial^k ≤ 2^(l*w*k) := by
    rw [pow_mul 2 (l*w) k,pow_mul 2 l w]
    exact Nat.pow_le_pow_left (w.factorial_le_pow.trans (Nat.pow_le_pow_left hl w)) _
  have hk : k*(1024*l) ≤ w := Nat.div_mul_le_self ..
  have hlpos : 1 ≤ l := Nat.succ_pos _
  have hk' : 1024*k ≤ w := by
    nlinarith only [hk,Nat.mul_le_mul_right k hlpos]
  have hkw : 2*k ≤ w := by omega
  have hm : 512*m ≤ w*(b+w) := by
    dsimp [m]
    nlinarith only [Nat.mul_le_mul_right w hk,Nat.mul_le_mul_right b hk',
      Nat.mul_le_mul_right (2*k) hk',Nat.mul_le_mul_left w hkw,Nat.zero_le (w*b)]
  have hcost : (2:ℝ)^m ≤ (2:ℝ)^((w:ℝ)*(b+w)/512) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<512)).mpr
    have hm' : (512:ℝ)*(m:ℝ) ≤ (w:ℝ)*(b+w) := by exact_mod_cast hm
    linarith only [hm']
  have hcompare : w.factorial^k*2^(k*(b+2*k)) ≤ 2^m := by
    rw [show m = l*w*k+k*(b+2*k) by rfl,pow_add]
    exact Nat.mul_le_mul_right _ hf
  let S := {H : Subgroup (Perm (Fin (b+w))) // HasSmallLocalAction w (largeOrbitOrderCutoff w) H}
  have hraw : Nat.card S ≤ (b+w).descFactorial w * 2^m * Nat.card (Subgroup (Perm (Fin b))) :=
    (card_small_local_actions_le b w k (largeOrbitOrderCutoff w) le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcompare))
  have h := hrow b 0 (2^m) S (by omega) (by exact_mod_cast hcost) (by simpa only [Nat.add_zero] using hraw)
  simpa only [Nat.add_zero,subgroupFamilyRatio,S] using h

/-- The normalized count of subgroups having any sufficiently large
small-order local action is exponentially small relative to smaller counts. -/
theorem large_small_order_orbit_recurrence :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n,
        HasSmallLocalAction w (largeOrbitOrderCutoff w) H) ≤
          (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  simpa only [one_mul] using large_width_recurrence (C := 1)
    (fun _ w => HasSmallLocalAction w (largeOrbitOrderCutoff w)) (fun _ => 0) (by norm_num) (by
      filter_upwards [large_small_order_orbit_deletion,eventually_ge_atTop 1] with w hrow hw
      refine ⟨by omega,?_⟩
      simpa only [Nat.add_zero,one_mul] using hrow)

end Erdos1162

/-- info: 'Erdos1162.large_small_order_orbit_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_small_order_orbit_recurrence
