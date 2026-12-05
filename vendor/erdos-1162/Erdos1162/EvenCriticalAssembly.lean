module

public import Erdos1162.CriticalProfileProduct
public import Erdos1162.EvenCriticalRankIncidence
public import Erdos1162.EvenCriticalWeightLoss
public import Erdos1162.FixedWidthColdBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even critical tail from the physical incidence bound

`EvenCriticalPhysicalIncidenceBound` requires one constant for all even profiles. It bounds the
count of subgroups projecting onto every local factor and omitting part of the profile quotient
kernel by that constant times the exceptional incidence sum. Assuming this bound, some `K` gives
family ratio at most `K 2^(-R/64)` for subgroups of `S_{2R}` with a realized critical profile
outside the canonical configuration image, for all large `R`
(`even_realized_critical_noncanonical_tail`).
-/

@[expose] public section

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- The physical incidence estimate still needed for the literal product of
the critical block groups. -/
def EvenCriticalPhysicalIncidenceBound : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (R : ℕ) (p : ↥(profileFiber R false)),
    (Nat.card (NoncanonicalProfileProduct p):ℝ) ≤
      A*exceptionalIncidenceSum R (p.val.1.1.1.1+p.val.1.2)

private theorem even_critical_gap_eq_loss {R : ℕ} (p : ↥(profileFiber R false)) :
    (R:ℝ)/2-((p.val.1.1.1.1+p.val.1.2 : ℕ):ℝ) = evenCriticalCentralLoss p.val := by
  obtain ⟨hm,hr⟩ := mem_profileFiber.mp p.property
  have hmark : p.val.2 = false := by
    cases h : p.val.2 with
    | false => rfl
    | true => cases (hm h)
  simp only [profileRank,lightDegree,hmark,Bool.toNat_false,Nat.add_zero] at hr
  have hreal : (p.val.1.1.2:ℝ) + 2*(p.val.1.1.1.1:ℝ) + 2*(p.val.1.1.1.2:ℝ) +
      4*(p.val.1.2:ℝ) = R := by exact_mod_cast (show
      p.val.1.1.2 + 2*p.val.1.1.1.1 + 2*p.val.1.1.1.2 + 4*p.val.1.2 = R by omega)
  unfold evenCriticalCentralLoss
  push_cast
  linarith only [hreal]

/-- The native even critical noncanonical ratio follows from the physical
product estimate. The labels and exact denominator come from the verified
configuration count. -/
theorem even_realized_critical_noncanonical_tail
    (hphysical : EvenCriticalPhysicalIncidenceBound) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
      subgroupFamilyRatio (2*R) (fun H => HasRealizedCriticalProfile (2*R) H ∧
        H ∉ Set.range (configurationEmbedding (2*R))) ≤ K*(2:ℝ)^(-(1/64:ℝ)*R) := by
  classical
  obtain ⟨A,hA,hphysical⟩ := hphysical
  let C : ℝ := A*16*2^97
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 768,
    eventually_shifted_pow_le_mul_two_rpow 1 1 (by norm_num : (0:ℝ)<1/32)] with R hR hdec
  replace hdec : ((R+1:ℕ):ℝ)^1*(2:ℝ)^(-(1/32:ℝ)*R) ≤ ((1+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/32:ℝ)/2)*R) := by
    have h := mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*R))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*R/2+-(1/32)*R = -((1/32)/2)*R by ring] at h
  let n := 2*R
  let G : ℝ := Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))
  let W := ∑ p ∈ profileFiber R false, profileWeight p
  let W' := ∑ p ∈ profileFiber R false, profileWeight p * (2:ℝ)^(-evenCriticalCentralLoss p)
  have hweight : W' ≤ 2*(2:ℝ)^(-(R:ℝ)/32)*W := evenProfileWeight_loss_sum_le hR
  have hR' : n/2 = R := by dsimp [n]; omega
  have hnMod : n%2=0 := by dsimp [n]; omega
  have hε : decide (n%2=1) = false := by simp [hnMod]
  have hbenchmark : subgroupCountBenchmark n = (n.factorial:ℝ)*G*W := by
    rw [← card_configuration_eq_benchmark, hR',hε]
    change (Nat.card (Σ p : ↥(profileFiber R false),
      ProfileLayout false p.val × Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) = _
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := R) (ε := false) (hp := Subtype.property _)]
    change (∑ p : ↥(profileFiber R false), (n.factorial:ℝ)*profileWeight p.val*G) = _
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.sum_coe_sort]
    change (n.factorial:ℝ)*(W*G) = _
    ring
  have hprof (p : ↥(profileFiber R false)) :
      (Nat.card (NoncanonicalProfileProduct p):ℝ) ≤
        (C*((R:ℝ)+1)*G)*(2:ℝ)^(-evenCriticalCentralLoss p.val) := by
    have hg : 0 ≤ (R:ℝ)/2-((p.val.1.1.1.1+p.val.1.2 : ℕ):ℝ) := by
      rw [even_critical_gap_eq_loss p]
      unfold evenCriticalCentralLoss
      positivity
    have hb := criticalExceptionalRankSum_le R (p.val.1.1.1.1+p.val.1.2) hg
    rw [even_critical_gap_eq_loss p] at hb
    apply ((hphysical R p).trans (mul_le_mul_of_nonneg_left hb hA)).trans_eq
    dsimp only [C,G]
    ring
  let P (H : Subgroup (Perm (Fin n))) := HasRealizedCriticalProfile n H ∧
    H ∉ Set.range (configurationEmbedding n)
  have hraw := card_realized_critical_outside_le n
  have hcastRight : Nat.card (Σ p : ↥(profileFiber (n/2) (decide (n%2=1))),
      ProfileLayout (decide (n%2=1)) p.val × NoncanonicalProfileProduct p) =
      Nat.card (Σ p : ↥(profileFiber R false), ProfileLayout false p.val × NoncanonicalProfileProduct p) := by
    rw [hR',hε]
  rw [hcastRight] at hraw
  have hcount : (Nat.card {H // P H}:ℝ) ≤
      (n.factorial:ℝ)*(C*((R:ℝ)+1)*G)*W' := by
    have hcast : (Nat.card {H // P H}:ℝ) ≤
        (Nat.card (Σ p : ↥(profileFiber R false), ProfileLayout false p.val × NoncanonicalProfileProduct p):ℝ) :=
      by exact_mod_cast hraw
    apply hcast.trans
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := R) (ε := false) (hp := Subtype.property _)]
    calc
      _ ≤ ∑ p : ↥(profileFiber R false), (n.factorial:ℝ)*profileWeight p.val*
          ((C*((R:ℝ)+1)*G)*(2:ℝ)^(-evenCriticalCentralLoss p.val)) := by
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_left (hprof p)
          (mul_nonneg (by positivity) (profileWeight_pos p.val).le)
      _ = _ := by
        rw [show W' = ∑ p : ↥(profileFiber R false),
          profileWeight p.val*(2:ℝ)^(-evenCriticalCentralLoss p.val) from
            (Finset.sum_coe_sort _ _).symm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [n]
        ring
  have hratio : subgroupFamilyRatio n P ≤
      (2*C)*((R:ℝ)+1)*(2:ℝ)^(-(R:ℝ)/32) := by
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
    apply (hcount.trans (mul_le_mul_of_nonneg_left hweight (by positivity))).trans_eq
    rw [hbenchmark]
    ring
  have hdec' : ((R:ℝ)+1)*(2:ℝ)^(-(R:ℝ)/32) ≤ 2*(2:ℝ)^(-(1/64:ℝ)*R) := by
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat, pow_one] at hdec
    convert hdec using 1
    congr 2
    ring
  exact hratio.trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdec' (by positivity)).trans_eq (by ring))

end Erdos1162

/-- info: 'Erdos1162.even_realized_critical_noncanonical_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.even_realized_critical_noncanonical_tail
