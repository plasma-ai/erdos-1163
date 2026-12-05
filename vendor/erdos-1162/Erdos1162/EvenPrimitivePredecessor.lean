module

public import Erdos1162.MarkedComparator
public import Erdos1162.PointStabilizerJordan
public import Erdos1162.SemisimpleCoverWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Even ambient row for primitive nonabelian minimal normals

Let `U` be primitive with a nonabelian minimal normal subgroup. There is `K` such that for all large
even `n`, the subgroups of `S_n` with a marked orbit with local action `U` have family ratio at most
`K 2^(-n/16)/n` times the sum of the unrestricted ratios below `n`
(`primitive_nonabelian_minimal_normal_even_ambient_row`). The proof charges the marked point
stabilizer to the predecessor benchmark, even when it saves a single label.
-/

public section

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem even_ambient_row_of_predecessor
    (a q : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m)
    (p : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hrow : ∀ᶠ n : ℕ in atTop,
      q n ≤
        D*((n+1:ℕ):ℝ)^p*(2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) *
          a (n-1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      q n ≤
        K*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, a m := by
  refine ⟨D*(2:ℝ)^(p+1),by positivity,?_⟩
  filter_upwards [hrow, eventually_ge_atTop 2,
    eventually_shifted_pow_le_mul_two_rpow 1 (p+1) (show (0:ℝ) < 1/8 by norm_num)]
    with n hn h₂ hpoly heven
  have hp : (n-1)%2 = 1 := by
    obtain ⟨k,hk⟩ := heven
    omega
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsum : a (n-1) ≤
      ∑ m ∈ Finset.range n, a m :=
    Finset.single_le_sum (f := a) (fun m _ => ha m)
      (Finset.mem_range.mpr (by omega))
  have he : (2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) ≤
      (2:ℝ)^(-(1/8:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hp,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    linarith [show (2:ℝ) ≤ n by exact_mod_cast h₂]
  have hpow : ((n+1:ℕ):ℝ)^p*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      (2:ℝ)^(p+1)*(2:ℝ)^(-(1/16:ℝ)*n)/n := by
    apply (le_div_iff₀ hnpos).mpr
    calc
      _ = ((((n+1:ℕ):ℝ)^p)*(n:ℝ))*(2:ℝ)^(-(1/8:ℝ)*n) := by ring
      _ ≤ ((n+1:ℕ):ℝ)^(p+1)*(2:ℝ)^(-(1/8:ℝ)*n) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) (by positivity))
          (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hpoly
          (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
        rw [mul_assoc,← Real.rpow_add (by norm_num),
          show (1/8:ℝ)*n/2+-(1/8:ℝ)*n = -(1/16:ℝ)*n by ring] at h
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using h
  calc
    _ ≤ (D*(((n+1:ℕ):ℝ)^p*(2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)))) *
          a (n-1) := by
      simpa only [mul_assoc] using hn
    _ ≤ (D*((2:ℝ)^(p+1)*(2:ℝ)^(-(1/16:ℝ)*n)/n)) *
          ∑ m ∈ Finset.range n, a m := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hD) hsum (ha (n-1))
        (by positivity)
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hpow
    _ = _ := by ring

/-- At even ambient degree, the predecessor benchmark pays for the marked
point stabilizer even when it saves just one label. -/
theorem primitive_nonabelian_minimal_normal_even_ambient_row
    {w : ℕ} (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  let L : Subgroup (Perm (Fin (w-1))) := pointStabilizerComparator U x
  obtain ⟨f,hf⟩ := quotient_has_point_stabilizer_comparator U x M
  let A := semisimpleCoverWeight (U ⧸ M) D 0
  let d := 2*D.n
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ (A*(b+1)^d)*Nat.card (OrbitQuotientMap J L) := by
    simpa only [A,d,semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one] using
      orbitQuotientMap_le_semisimple_cover J M D L f hf
  have hw : 0 < w := Nat.zero_lt_of_lt x.isLt
  have hrow := subgroupFamilyRatio_le_marked_predecessor_parity (D := A) (d := d)
    hw U L (fun _ _ => True) (fun _ _ _ => trivial) hcomp
  exact even_ambient_row_of_predecessor (fun n => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U))
    (fun m => familyRatio_nonneg m _) (w+d+3) (64*(A:ℝ)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hrow

/-- info: 'Erdos1162.primitive_nonabelian_minimal_normal_even_ambient_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nonabelian_minimal_normal_even_ambient_row

end Erdos1162
