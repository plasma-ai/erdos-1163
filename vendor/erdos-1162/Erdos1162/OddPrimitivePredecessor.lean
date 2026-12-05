module

public import Erdos1162.JointCriticalCount
public import Erdos1162.MarkedComparator
public import Erdos1162.ParityRecurrence
public import Erdos1162.SemisimpleCoverWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd ambient rows for primitive nonabelian actions

Defines `EvenRemainderHasPolynomialForwardBounds` for subgroups outside the configuration embedding
in even degree. Assuming this bound, `primitive_nonabelian_minimal_normal_odd_ambient_row` treats a
primitive `U ≤ S_w` with `w ≥ 13` and a nonabelian minimal normal subgroup. For each `k` there is a
constant `K` such that, for all sufficiently large odd `n`, the family ratio of subgroups inducing
`U` is at most `K/(n+1)^k` times one plus the sum of the total ratios in smaller degrees.
-/

public section

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- A forward estimate for subgroups outside the canonical family in even
degree, strong enough to pay any fixed polynomial placement cost. -/
def EvenRemainderHasPolynomialForwardBounds : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
    subgroupFamilyRatio n (fun H => H ∉ Set.range (configurationEmbedding n)) ≤
      C/((n+1:ℕ):ℝ)^k *
        (1+∑ m ∈ Finset.range (n+1), subgroupFamilyRatio m (fun _ => True))

private theorem joint_projection_error_le_inverse_pow (w k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) ≤
        B/((n+1:ℕ):ℝ)^k := by
  let C : ℝ := 10*(2:ℝ)^(4*w)*(w+1)
  let B : ℝ := C*(2:ℝ)^(w+k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B,by positivity,?_⟩
  filter_upwards [
    eventually_shifted_pow_le_mul_two_rpow 1 (w+k) (show (0:ℝ) < 1/8 by norm_num)]
    with n hn
  let b : ℝ := (n:ℝ)+1
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : (2:ℝ)^(-((1/8:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : b^(w+k)*(2:ℝ)^(-(n:ℝ)/8) ≤ (2:ℝ)^(w+k) := by
    rw [show -(n:ℝ)/8 = -(1/8:ℝ)*n by ring]
    have h := (mul_le_of_le_one_right (show (0:ℝ) ≤ (2:ℝ)^(w+k) by positivity) hs)
    apply le_trans _ h
    have hn' := mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rw [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8:ℝ)*n = -((1/8:ℝ)/2)*n by ring] at hn'
    simpa only [b,Nat.cast_add,Nat.cast_one,Nat.reduceAdd,Nat.cast_ofNat] using hn'
  rw [Nat.cast_add,Nat.cast_one]
  change C*b^w*(2:ℝ)^(-(n:ℝ)/8) ≤ B/b^k
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  calc
    _ = C*(b^(w+k)*(2:ℝ)^(-(n:ℝ)/8)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hC

/-- The critical part of the even predecessor has exponentially few
realizations of the literal point-stabilizer comparator. The general
even remainder bound then pays for odd ambient degrees. -/
theorem primitive_nonabelian_minimal_normal_odd_ambient_row
    {w : ℕ} (hw : 13 ≤ w) (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (x : Fin w) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (heven : EvenRemainderHasPolynomialForwardBounds) :
    ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  let L : Subgroup (Perm (Fin (w-1))) := pointStabilizerComparator U x
  obtain ⟨f,hf⟩ := quotient_has_point_stabilizer_comparator U x M
  let A := semisimpleCoverWeight (U ⧸ M) D 0
  let d := 2*D.n
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u L
  let a (n : ℕ) := subgroupFamilyRatio n (fun _ => True)
  have ha (n : ℕ) : 0 ≤ a n := familyRatio_nonneg n _
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ (A*(b+1)^d)*Nat.card (OrbitQuotientMap J L) := by
    simpa only [A,d,semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one] using
      orbitQuotientMap_le_semisimple_cover J M D L f hf
  have hpre := subgroupFamilyRatio_le_marked_predecessor (D := A) (d := d)
    (show 0 < w by omega) U L P (fun _ _ h => h) hcomp
  refine odd_forward_row_of_even_predecessor a (fun n => subgroupFamilyRatio n (P n))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U)) ha
    (w+d+3) (64*(A:ℝ)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (hpre.mono fun _ h _ => h) ?_
  intro k
  obtain ⟨C,hC,hCbound⟩ := heven k
  obtain ⟨B,hB,hBbound⟩ := joint_projection_error_le_inverse_pow w k
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  filter_upwards [hCbound,hBbound] with n hn hBbound hpar
  let b : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1+∑ m ∈ Finset.range (n+1), a m
  have hS : 1 ≤ S := by
    dsimp only [S]
    linarith only [Finset.sum_nonneg (s := Finset.range (n+1)) (fun m _ => ha m)]
  have hb : 0 < b := pow_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
  have he := even_pointStabilizer_ratio_le_outside_canonical hpar hw U hU x
  apply he.trans
  change _ ≤ (C+B)/b*S
  calc
    _ ≤ C/b*S+B/b := add_le_add (hn hpar) hBbound
    _ ≤ C/b*S+B/b*S := add_le_add le_rfl (le_mul_of_one_le_right (div_nonneg hB hb.le) hS)
    _ = _ := by rw [add_div,add_mul]

/-- info: 'Erdos1162.primitive_nonabelian_minimal_normal_odd_ambient_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nonabelian_minimal_normal_odd_ambient_row

end Erdos1162
