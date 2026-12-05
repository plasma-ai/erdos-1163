module

public import Erdos1162.OddCriticalContraction
public import Erdos1162.OddCriticalWeights

/-!
# Exponential tail of odd noncanonical critical profiles

`odd_noncanonical_realized_profile_tail` shows that in degree `2R+1` the subgroups with a realized
critical profile outside the configuration embedding have family ratio eventually at most
`K·2^(-R/64)`. The gap of the contracted even profile equals its even critical central loss.
-/

@[expose] public section
open Equiv Filter
namespace Erdos1162
private theorem contracted_gap_eq_loss {R : ℕ} (p : ↥(profileFiber R false)) :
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

theorem odd_noncanonical_realized_profile_tail :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
      subgroupFamilyRatio (2*R+1) (fun H => HasRealizedCriticalProfile (2*R+1) H ∧
        H ∉ Set.range (configurationEmbedding (2*R+1))) ≤ K*(2:ℝ)^(-(1/64:ℝ)*R) := by
  classical
  let A : ℝ := 4
  have hA : 0 ≤ A := by norm_num [A]
  let C : ℝ := A*16*2^97
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 768,
    eventually_shifted_pow_le_mul_two_rpow 1 2 (by norm_num : (0:ℝ)<1/32)] with R hR hdec
  replace hdec : ((R+1:ℕ):ℝ)^2*(2:ℝ)^(-(1/32:ℝ)*R) ≤ ((1+1:ℕ):ℝ)^2*(2:ℝ)^(-((1/32:ℝ)/2)*R) := by
    have h := mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*R))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*R/2+-(1/32)*R = -((1/32)/2)*R by ring] at h
  let n := 2*R+1
  let G : ℝ := Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))
  let W := ∑ p ∈ profileFiber R true, profileWeight p
  let loss (p : ↥(profileFiber R true)) := evenCriticalCentralLoss (oddProfileToEven p).val
  let W' := ∑ p : ↥(profileFiber R true), profileWeight p.val * (2:ℝ)^(-loss p)
  have heven := evenProfileWeight_loss_sum_le hR
  have hweight : W' ≤ (2*((R:ℝ)+1))*(2*(2:ℝ)^(-(R:ℝ)/32))*W := by
    have h := odd_profile_weighted_transfer R
      (fun q => (2:ℝ)^(-evenCriticalCentralLoss q.val)) (fun _ => by positivity)
    have heven' : (∑ q : ↥(profileFiber R false), profileWeight q.val *
        (2:ℝ)^(-evenCriticalCentralLoss q.val)) ≤
        2*(2:ℝ)^(-(R:ℝ)/32)*∑ q ∈ profileFiber R false, profileWeight q := by
      rw [← Finset.sum_coe_sort (profileFiber R false) (fun q => profileWeight q * (2:ℝ)^(-evenCriticalCentralLoss q))] at heven
      exact heven
    exact h.trans ((mul_le_mul_of_nonneg_left (heven'.trans
      (mul_le_mul_of_nonneg_left (even_weight_sum_le_odd R) (by positivity))) (by positivity)).trans_eq
        (mul_assoc ..).symm)
  have hR' : n/2 = R := by dsimp [n]; omega
  have hnMod : n%2=1 := by dsimp [n]; omega
  have hε : decide (n%2=1) = true := by simp [hnMod]
  have hbenchmark : subgroupCountBenchmark n = (n.factorial:ℝ)*G*W := by
    rw [← card_configuration_eq_benchmark, hR',hε]
    change (Nat.card (Σ p : ↥(profileFiber R true),
      ProfileLayout true p.val × Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) = _
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := R) (ε := true) (hp := Subtype.property _)]
    change (∑ p : ↥(profileFiber R true), (n.factorial:ℝ)*profileWeight p.val*G) = _
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.sum_coe_sort]
    change (n.factorial:ℝ)*(W*G) = _
    ring
  have hprof (p : ↥(profileFiber R true)) :
      (Nat.card (NoncanonicalProfileProduct p):ℝ) ≤
        (C*((R:ℝ)+1)*G)*(2:ℝ)^(-loss p) := by
    let q := oddProfileToEven p
    have hg : 0 ≤ (R:ℝ)/2-((q.val.1.1.1.1+q.val.1.2 : ℕ):ℝ) := by
      rw [contracted_gap_eq_loss q]
      unfold evenCriticalCentralLoss
      positivity
    have hb := criticalExceptionalRankSum_le R (q.val.1.1.1.1+q.val.1.2) hg
    rw [contracted_gap_eq_loss q] at hb
    have hph : (Nat.card (NoncanonicalProfileProduct p) : ℝ) ≤ Nat.card (NoncanonicalProfileProduct q) := by
      exact_mod_cast card_odd_noncanonical_profile_product_le_even p
    apply (hph.trans ((card_even_noncanonical_profile_product_le q).trans (mul_le_mul_of_nonneg_left hb hA))).trans_eq
    dsimp only [C,G]
    ring
  let P (H : Subgroup (Perm (Fin n))) := HasRealizedCriticalProfile n H ∧
    H ∉ Set.range (configurationEmbedding n)
  have hraw := card_realized_critical_outside_le n
  have hcastRight : Nat.card (Σ p : ↥(profileFiber (n/2) (decide (n%2=1))),
      ProfileLayout (decide (n%2=1)) p.val × NoncanonicalProfileProduct p) =
      Nat.card (Σ p : ↥(profileFiber R true), ProfileLayout true p.val × NoncanonicalProfileProduct p) := by
    rw [hR',hε]
  rw [hcastRight] at hraw
  have hcount : (Nat.card {H // P H}:ℝ) ≤
      (n.factorial:ℝ)*(C*((R:ℝ)+1)*G)*W' := by
    have hcast : (Nat.card {H // P H}:ℝ) ≤
        (Nat.card (Σ p : ↥(profileFiber R true), ProfileLayout true p.val × NoncanonicalProfileProduct p):ℝ) :=
      by exact_mod_cast hraw
    apply hcast.trans
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := R) (ε := true) (hp := Subtype.property _)]
    calc
      _ ≤ ∑ p : ↥(profileFiber R true), (n.factorial:ℝ)*profileWeight p.val*
          ((C*((R:ℝ)+1)*G)*(2:ℝ)^(-loss p)) := by
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_left (hprof p)
          (mul_nonneg (by positivity) (profileWeight_pos p.val).le)
      _ = _ := by
        rw [show W' = ∑ p : ↥(profileFiber R true), profileWeight p.val*(2:ℝ)^(-loss p) from rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [n]
        ring
  have hratio : subgroupFamilyRatio n P ≤
      (4*C)*((R:ℝ)+1)^2*(2:ℝ)^(-(R:ℝ)/32) := by
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
    apply (hcount.trans (mul_le_mul_of_nonneg_left hweight (by positivity))).trans_eq
    rw [hbenchmark]
    ring
  have hdec' : ((R:ℝ)+1)^2*(2:ℝ)^(-(R:ℝ)/32) ≤ 4*(2:ℝ)^(-(1/64:ℝ)*R) := by
    norm_num only [Nat.cast_add,Nat.cast_one,Nat.reduceAdd,Nat.cast_ofNat,one_add_one_eq_two,Nat.reducePow] at hdec
    convert hdec using 1
    congr 2
    ring
  exact hratio.trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdec' (by positivity)).trans_eq (by ring))

end Erdos1162
