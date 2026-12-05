module

public import Erdos1162.CriticalCyclicFourOrbitChart
public import Erdos1162.MixedEvenCriticalPhysicalCount
public import Erdos1162.ProfileWeightGrowth
public import Erdos1162.RemainderCount
import all Erdos1162.BenchmarkPointingSquare
import Erdos1162.FixedWidthColdBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Count of realized mixed even critical profiles

Bounds the subgroups of `S_n`, `n = 2r+4a`, realized by one labelled cyclic-four packet and a
normalized critical profile on its complement. `card_realized_mixedEvenCriticalProfile_le` encodes
each by its packet labels, profile coordinates and a subgroup of the action product with full
projections. For `0 < a`, `realized_mixedEvenCriticalProfile_ratio_le` bounds the family ratio by an
explicit product of powers of `n+1` and `2(n+1)`, the number of subspaces of `(ZMod 2)^a`, and
`2^(92-n/4)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos1162

/-- Profile coordinates and ordered packet labels encode the literal
mixed subgroup, including correlations between the two sets of orbits. -/
theorem card_realized_mixedEvenCriticalProfile_le (r a : ℕ) :
    Nat.card {H // HasRealizedMixedEvenCriticalProfile r a H} ≤
      (2*r+4*a).descFactorial (4*a)*
      Nat.card (Σ p : ↥(profileFiber r false), ProfileLayout false p.val ×
        {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
          HasFullMixedEvenCriticalProjections p a J}) := by
  classical
  let U := Fin (4*a) ↪ Fin (2*r+4*a)
  let P := ↥(profileFiber r false)
  let X := {H // HasRealizedMixedEvenCriticalProfile r a H}
  let F (p : P) := {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
    HasFullMixedEvenCriticalProjections p a J}
  let C := U × (Σ p : P, ProfileLayout false p.val × F p)
  let build (c : C) := c.2.2.2.val.map (criticalCyclicFourChartHom c.1 c.2.1 c.2.2.1)
  have hc (H : X) : ∃ c : C, build c = H.val := by
    obtain ⟨u,p,l,J,hJ,hmap⟩ := H.property
    exact ⟨⟨u,p,l,J,hJ⟩,hmap⟩
  let encode (H : X) : C := (hc H).choose
  have hrecover (H : X) : build (encode H) = H.val := (hc H).choose_spec
  have hi : Function.Injective encode := fun H J h =>
    Subtype.ext ((hrecover H).symm.trans ((congrArg build h).trans (hrecover J)))
  have h := Nat.card_le_card_of_injective encode hi
  dsimp only [C,U] at h
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _ ↪ Fin _),Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin] at h

/-- The packet placement cost cancels the missing factorial of the critical
profile. The normalized mixed count keeps only the shifted profile weight. -/
theorem realized_mixedEvenCriticalProfile_ratio_le {r a : ℕ} (ha : 0 < a) :
    subgroupFamilyRatio (2*r+4*a) (HasRealizedMixedEvenCriticalProfile r a) ≤
      128*((2*r+4*a : ℕ)+1 : ℝ)^2*(2*((2*r+4*a : ℕ)+1 : ℝ))^(2*a+1)*
        (Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) : ℝ)*
        (2 : ℝ)^(92-((2*r+4*a : ℕ) : ℝ)/4) := by
  classical
  let n := 2*r+4*a
  let R := r+2*a
  let T : ℝ := Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2))
  let G : ℝ := Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))
  let Z : ℝ := (2 : ℝ)^(92-(n : ℝ)/4)
  let P := ↥(profileFiber r false)
  let F (p : P) := {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
    HasFullMixedEvenCriticalProjections p a J}
  let W := ∑ p ∈ profileFiber r false, profileWeight p
  let W' := ∑ p ∈ profileFiber R false, profileWeight p
  have hn : n/2 = R := by dsimp only [n,R]; omega
  have hε : decide (n%2=1) = false := by
    have h : n%2 = 0 := by dsimp only [n]; omega
    simp [h]
  have hbenchmark : subgroupCountBenchmark n = (n.factorial : ℝ)*G*W' := by
    rw [benchmark_eq_profileWeight_sum,hn,hε]
  have hfactorial : n.descFactorial (4*a)*(2*r).factorial = n.factorial := by
    have hsub : n-4*a = 2*r := by dsimp only [n]; omega
    rw [mul_comm,← hsub,Nat.factorial_mul_descFactorial (by dsimp only [n]; omega)]
  have hprofile (p : P) : (Nat.card (F p) : ℝ) ≤ 64*T*((n : ℝ)+1)^2*Z*G := by
    have hc : Fintype.card (EvenQuadraticBlock p) ≤ r := by
      rw [← Nat.card_eq_fintype_card,card_evenQuadraticBlock]
      have hp := (mem_profileFiber.mp p.property).2
      unfold profileRank lightDegree at hp
      omega
    have hbound := card_fullMixedEvenCriticalProjections_le ha p
    have hpoly : ((r : ℝ)+a+1)*(Fintype.card (EvenQuadraticBlock p)+1) ≤ ((n : ℝ)+1)^2 := by
      rw [pow_two]
      have hr : (r : ℝ)+a+1 ≤ (n : ℝ)+1 := by
        exact_mod_cast (show r+a+1 ≤ n+1 by dsimp only [n]; omega)
      have hc' : (Fintype.card (EvenQuadraticBlock p) : ℝ)+1 ≤ (n : ℝ)+1 := by
        exact_mod_cast (show Fintype.card (EvenQuadraticBlock p)+1 ≤ n+1 by dsimp only [n]; omega)
      exact mul_le_mul hr hc' (by positivity) (by positivity)
    have hz : (2 : ℝ)^(92-(r+2*a : ℝ)/2) = Z := by
      dsimp only [Z,n]
      push_cast
      congr 1
      ring
    rw [hz] at hbound
    apply hbound.trans
    dsimp only [T,G,R]
    calc
      _ = 64*(Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) : ℝ)*
          (((r : ℝ)+a+1)*(Fintype.card (EvenQuadraticBlock p)+1))*Z*
          Nat.card (Submodule (ZMod 2) (Fin (r+2*a) → ZMod 2)) := by ring
      _ ≤ _ := by gcongr
  have hraw := card_realized_mixedEvenCriticalProfile_le r a
  have hraw' : (Nat.card {H // HasRealizedMixedEvenCriticalProfile r a H} : ℝ) ≤
      (n.descFactorial (4*a) : ℝ)*Nat.card (Σ p : P,ProfileLayout false p.val × F p) := by
    exact_mod_cast hraw
  have hcount : (Nat.card {H // HasRealizedMixedEvenCriticalProfile r a H} : ℝ) ≤
      (n.factorial : ℝ)*(64*T*((n : ℝ)+1)^2*Z*G)*W := by
    apply hraw'.trans
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := r) (ε := false) (hp := Subtype.property _)]
    calc
      _ ≤ (n.descFactorial (4*a) : ℝ)*∑ p : P,
          ((2*r).factorial : ℝ)*profileWeight p.val*(64*T*((n : ℝ)+1)^2*Z*G) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hprofile p)
          (mul_nonneg (by positivity) (profileWeight_pos p.val).le)
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_coe_sort]
        have hfac := congrArg (fun m : ℕ => (m : ℝ)) hfactorial
        push_cast at hfac
        rw [← hfac]
        change _ = _*_*W
        dsimp only [W]
        ring
  have hweights : W ≤ 2*(2*((n : ℝ)+1))^(2*a+1)*W' := by
    have h := profileWeight_sum_le_shifted r (2*a) false false
    apply h.trans
    have hbase : 2*((R : ℝ)+1) ≤ 2*((n : ℝ)+1) := by
      exact_mod_cast (show 2*(R+1) ≤ 2*(n+1) by dsimp only [R,n]; omega)
    have hW : 0 ≤ W' := Finset.sum_nonneg fun p _ => (profileWeight_pos p).le
    apply mul_le_mul_of_nonneg_right _ hW
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    convert hbase using 1
    ring
  change subgroupFamilyRatio n _ ≤ 128*((n : ℝ)+1)^2*(2*((n : ℝ)+1))^(2*a+1)*T*Z
  rw [subgroupFamilyRatio]
  apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
  apply (hcount.trans (mul_le_mul_of_nonneg_left hweights (by positivity))).trans_eq
  rw [hbenchmark]
  ring

/-- info: 'Erdos1162.realized_mixedEvenCriticalProfile_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realized_mixedEvenCriticalProfile_ratio_le

end Erdos1162
