module

public import Erdos1162.FivePairTenComparison
public import Erdos1162.OddSupportPredecessor
import all Erdos1162.CyclicOrbitDeletion
import all Erdos1162.FiveActionDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial bounds for actions on five pairs

Defines `HasOriginalFivePairTenModel`, a transitive subgroup of `S_10` with a minimal block of size
two, and `HasOriginalFivePairTenAction`, the subgroups inducing such an action on some ten labels.
`five_pair_ten_even_polynomial` gives every even polynomial forward bound for these subgroups, and
`five_pair_ten_odd_polynomial` gives the odd bounds assuming
`EvenRemainderHasPolynomialForwardBounds`, applied to the marked five-label predecessor.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- A literal ten-point transitive action with a minimal block of size two. -/
def HasOriginalFivePairTenModel (U : Subgroup (Perm (Fin 10))) : Prop :=
  ∃ h : IsPretransitive U (Fin 10), letI := h
    ∃ (x : Fin 10) (B : Set (Fin 10)), IsMinimalBlock U x B ∧ Nat.card B = 2

/-- The subgroup induces the action of an actual system of five pairs. -/
def HasOriginalFivePairTenAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 10)), HasOriginalFivePairTenModel U ∧ ∃ u, InducesLocalAction H u U

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem five_pair_ten_local_row
    (U : Subgroup (Perm (Fin 10))) (T : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hD : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T))
    (b k : ℕ) (hk : (b+5)/2+k ≤ (b+10)/2)
    (P : Subgroup (Perm (Fin (b+5))) → Prop)
    (hP : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J T)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+5))) // P H}) :
    subgroupFamilyRatio (b+10) (fun H => ∃ u, InducesLocalAction H u U) ≤
      (4*(2:ℝ)^(((k:ℝ)+1)/4)*(2:ℝ)^7*D)*((b+11:ℕ):ℝ)^12 *
        (2:ℝ)^((1/2-(k:ℝ)/4)*b)*subgroupFamilyRatio (b+5) P := by
  classical
  let n := b+10
  let m := b+5
  let p : ℝ := ((n+1:ℕ):ℝ)
  let a := (k:ℝ)/4
  let C : ℝ := 4*(2:ℝ)^(((k:ℝ)+1)/4)*(2:ℝ)^7
  let src := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U}
  let tgt := {H : Subgroup (Perm (Fin m)) // P H}
  have hm : m+5=n := rfl
  have hcount : Nat.card src ≤ n.descFactorial 10 * (D*2^(b/2)*Nat.card tgt) := by
    apply (card_subgroups_with_local_action_le_sum b 10 U).trans
    apply Nat.mul_le_mul_left
    apply (Finset.sum_le_sum fun J _ => hD b J).trans
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hP
  have hcountR : (Nat.card src:ℝ) ≤ (n.descFactorial 10:ℝ) * (D*(2:ℝ)^((1/2:ℝ)*b)*Nat.card tgt) := by
    apply (show (Nat.card src:ℝ) ≤ (n.descFactorial 10:ℝ) * (D*(2:ℝ)^(b/2:ℕ)*Nat.card tgt)
      by exact_mod_cast hcount).trans
    gcongr
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show ((b/2:ℕ):ℝ) ≤ (b:ℝ)/2 from Nat.cast_div_le]
  have hsplit : (n.descFactorial 10:ℝ) = (m.descFactorial 5:ℝ)*(n.descFactorial 5:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := n) (k := 5) (m := 10) (by decide)).symm
    rw [show n-5=m by omega, show (10:ℕ)-5=5 by decide] at h
    exact_mod_cast h
  have hmark : (m.descFactorial 5:ℝ) ≤ p^5 := by
    dsimp only [p]
    exact_mod_cast (Nat.descFactorial_le_pow m 5).trans
      (Nat.pow_le_pow_left (show m ≤ n+1 by dsimp [m,n]; omega) 5)
  have hbgt : (n.descFactorial 5:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark n ≤
      C*p^7*(2:ℝ)^(-a*m) := by
    have h := benchmark_pointing_le_of_half_difference m 5 k (by simpa only [hm] using hk)
    rw [hm] at h
    convert h using 1
    dsimp only [C,p,a]
    push_cast
    norm_num only [show (5+2:ℕ)=7 by decide]
    rw [mul_pow]
    ring
  have hexp : (2:ℝ)^(-a*m)*(2:ℝ)^((1/2:ℝ)*b) ≤ (2:ℝ)^((1/2-a)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hmb : (b:ℝ) ≤ m := by exact_mod_cast (show b ≤ m by dsimp [m]; omega)
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hmb)]
  have hB := subgroupCountBenchmark_pos m
  have hN := subgroupCountBenchmark_pos n
  have hratio := familyRatio_nonneg m P
  change (Nat.card src:ℝ)/subgroupCountBenchmark n ≤
    (C*D)*((b+11:ℕ):ℝ)^12*(2:ℝ)^((1/2-a)*b)*subgroupFamilyRatio m P
  have hp : p = ((b+11:ℕ):ℝ) := rfl
  rw [← hp]
  apply (div_le_div_of_nonneg_right hcountR hN.le).trans
  rw [hsplit]
  calc
    _ = ((m.descFactorial 5:ℝ)*D) *
        (((n.descFactorial 5:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark n)*
          (2:ℝ)^((1/2:ℝ)*b))*subgroupFamilyRatio m P := by
        unfold subgroupFamilyRatio
        change _ = _ * _ * ((Nat.card tgt : ℝ) / subgroupCountBenchmark m)
        field_simp [hB.ne',hN.ne']
    _ ≤ (p^5*D) * ((C*p^7*(2:ℝ)^(-a*m))*(2:ℝ)^((1/2:ℝ)*b))*
        subgroupFamilyRatio m P := by
      gcongr
    _ = (C*D)*p^12*((2:ℝ)^(-a*m)*(2:ℝ)^((1/2:ℝ)*b))*subgroupFamilyRatio m P := by ring
    _ ≤ _ := by gcongr

private theorem five_pair_ten_local_even_polynomial
    (U : Subgroup (Perm (Fin 10))) (T : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hD : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let C : ℝ := 4*(2:ℝ)^(((3:ℝ)+1)/4)*(2:ℝ)^7*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro k
  refine ⟨C*(2:ℝ)^(12+k),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 20,
    eventually_shifted_pow_le_mul_two_rpow 1 (12+k) (show (0:ℝ)<1/8 by norm_num)]
    with n hn1 hpoly
  intro hn
  let b := n-10
  let m := b+5
  let p : ℝ := ((n+1:ℕ):ℝ)
  replace hpoly : p^(12+k)*(2:ℝ)^(-(1/8:ℝ)*n) ≤ ((1+1:ℕ):ℝ)^(12+k)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8:ℝ)*n = -((1/8:ℝ)/2)*n by ring] at h
  have hnb : b+10=n := by dsimp [b]; omega
  have hk : (b+5)/2+3 ≤ (b+10)/2 := by
    obtain ⟨j,hj⟩ := hn
    omega
  have hs : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J T)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+5))) // True} := by
    have h := orbitQuotientMap_tail_le b 5 0 0 T
    change _ ≤ Nat.card (Set.univ : Set (Subgroup (Perm (Fin (b+5)))))
    rw [Nat.card_congr (Equiv.Set.univ _)]
    simpa using h
  have hrow := five_pair_ten_local_row U T D hD b 3 hk (fun _ => True) hs
  simp only [Nat.cast_ofNat,show (1/2:ℝ)-3/4=-(1/4) by norm_num] at hrow
  rw [show b+11=n+1 by omega,hnb] at hrow
  change subgroupFamilyRatio n _ ≤ C*p^12*(2:ℝ)^(-(1/4:ℝ)*b)*totalRatio m at hrow
  have hm : m < n := by dsimp [m]; omega
  have hsum : totalRatio m ≤ evenForwardSum n := by
    apply (Finset.single_le_sum (f := totalRatio) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr (show m < n+1 by omega))).trans
    exact le_add_of_nonneg_left zero_le_one
  have hdec : (2:ℝ)^(-(1/4:ℝ)*b) ≤ (2:ℝ)^(-(1/8:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast (show n ≤ 2*b by omega)]
  have hp : p^12*(2:ℝ)^(-(1/4:ℝ)*b) ≤ (2:ℝ)^(12+k)/p^k := by
    apply (le_div_iff₀ (show 0 < p^k by dsimp [p]; positivity)).mpr
    rw [show p^12*(2:ℝ)^(-(1/4:ℝ)*b)*p^k = p^(12+k)*(2:ℝ)^(-(1/4:ℝ)*b) by rw [pow_add]; ring]
    apply (mul_le_mul_of_nonneg_left hdec (by dsimp [p]; positivity)).trans
    have h₁ : (2:ℝ)^(-((1/8:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    exact hpoly.trans (by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using
        mul_le_of_le_one_right (show 0 ≤ ((1+1:ℕ):ℝ)^(12+k) by positivity) h₁)
  refine hrow.trans ?_
  rw [mul_assoc C]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hp hC) hsum
    (familyRatio_nonneg m _) (by positivity)).trans_eq (by ring)

private theorem five_pair_ten_local_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds)
    (U : Subgroup (Perm (Fin 10))) (T : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hD : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T)) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let C : ℝ := 4*(2:ℝ)^(((2:ℝ)+1)/4)*(2:ℝ)^7*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro k
  obtain ⟨K,hK,hrow⟩ := even_safe_odd_support_predecessor_polynomial heven (12+k)
  refine ⟨C*K*(2:ℝ)^(12+k),by positivity,?_⟩
  let m (n : ℕ) := n-10+5
  have hmLim : Tendsto m atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro a
    refine ⟨a+10,fun n hn => ?_⟩
    dsimp [m]
    omega
  filter_upwards [hmLim.eventually hrow,eventually_ge_atTop 20] with n hn hsize
  intro ho
  let b := n-10
  let p : ℝ := ((n+1:ℕ):ℝ)
  let q : ℝ := ((m n+1:ℕ):ℝ)
  have hnb : b+10=n := by dsimp [b]; omega
  have hk : (b+5)/2+2 ≤ (b+10)/2 := by omega
  have hme : Even (m n) := by
    obtain ⟨a,ha⟩ := ho
    refine ⟨a-2,?_⟩
    dsimp [m]
    omega
  have hs := card_odd_local_quotient_maps_sum_le_safe_predecessors (b := b)
    (by decide : Odd 5) T
  have hh := five_pair_ten_local_row U T D hD b 2 hk SafeOddSupportPredecessor hs
  simp only [Nat.cast_ofNat,show (1/2:ℝ)-2/4=0 by norm_num,zero_mul,Real.rpow_zero,mul_one] at hh
  rw [show b+11=n+1 by omega,hnb] at hh
  change subgroupFamilyRatio n _ ≤ C*p^12*subgroupFamilyRatio (m n) SafeOddSupportPredecessor at hh
  have hm : m n+1 ≤ n := by dsimp [m]; omega
  have hsum : evenForwardSum (m n) ≤ 1+∑ j ∈ Finset.range n,totalRatio j := by
    unfold evenForwardSum
    apply add_le_add_right
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun j _ _ => familyRatio_nonneg j _)
  have hpq : p ≤ 2*q := by
    dsimp only [p,q]
    exact_mod_cast (show n+1 ≤ 2*(m n+1) by dsimp [m]; omega)
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hpow : p^12*(K/q^(12+k)) ≤ K*(2:ℝ)^(12+k)/p^k := by
    have ht := pow_le_pow_left₀ hp.le hpq (12+k)
    rw [mul_pow] at ht
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    calc
      _ = K*(p^(12+k)/q^(12+k)) := by rw [pow_add]; ring
      _ ≤ K*(2:ℝ)^(12+k) := by
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hq _)).mpr ht) hK
  refine hh.trans ?_
  have hz := hn hme
  change subgroupFamilyRatio (m n) SafeOddSupportPredecessor ≤ K/q^(12+k)*evenForwardSum (m n) at hz
  calc
    _ ≤ C*p^12*(K/q^(12+k)*evenForwardSum (m n)) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = C*(p^12*(K/q^(12+k)))*evenForwardSum (m n) := by ring
    _ ≤ C*(K*(2:ℝ)^(12+k)/p^k)*(1+∑ j ∈ Finset.range n,totalRatio j) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hsum
        (zero_le_one.trans (one_le_evenForwardSum _)) (by positivity)
    _ = _ := by ring

/-- Every actual five-pair model satisfies the even forward bound. -/
theorem five_pair_ten_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalFivePairTenAction H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // HasOriginalFivePairTenModel U}
  have h := even_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val) (fun U => by
      obtain ⟨ht,x,B,hB,hsize⟩ := U.property
      let := ht
      obtain ⟨V,D,hD⟩ := five_pair_ten_quotient_maps_le U.val hB hsize
      exact five_pair_ten_local_even_polynomial U.val V D hD)
  apply h.mono
  rintro _ _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

/-- At odd ambient degrees the five-pair row uses the even remainder
bound on the marked five-label predecessor. -/
theorem five_pair_ten_odd_polynomial (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasOriginalFivePairTenAction H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // HasOriginalFivePairTenModel U}
  have h := odd_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val) (fun U => by
      obtain ⟨ht,x,B,hB,hsize⟩ := U.property
      let := ht
      obtain ⟨V,D,hD⟩ := five_pair_ten_quotient_maps_le U.val hB hsize
      exact five_pair_ten_local_odd_polynomial heven U.val V D hD)
  apply h.mono
  rintro _ _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.five_pair_ten_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.five_pair_ten_even_polynomial

/-- info: 'Erdos1162.five_pair_ten_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.five_pair_ten_odd_polynomial
