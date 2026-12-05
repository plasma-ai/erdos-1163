module

public import Erdos1162.BinaryQuadraticLifts
public import Erdos1162.EvenCriticalAssembly
public import Erdos1162.EvenCriticalKernelChart
public import Erdos1162.QuadraticRelationIncidence
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physical incidence count for even critical profiles

For each even profile product, the subgroups projecting onto every local factor and omitting part of
the profile quotient kernel number at most four times the exceptional incidence sum
(`card_even_noncanonical_profile_product_le`), proving `EvenCriticalPhysicalIncidenceBound`. In
degree `2R`, the family ratio of groups with a realized critical profile outside the canonical
configuration image is eventually at most `K 2^(-R/64)` for some `K`
(`even_noncanonical_realized_profile_tail`). For each `k`, it is at most `Kₖ/(n+1)^k` for some `Kₖ`
and all sufficiently large even `n` (`even_noncanonical_realized_profile_polynomial`).
-/

@[expose] public section

open Filter

namespace Erdos1162

set_option maxHeartbeats 1000000 in
/-- Every noncanonical subgroup of the literal even profile product is
counted by the corresponding binary quotient incidence. -/
theorem card_even_noncanonical_profile_product_le {R : ℕ} (p : ↥(profileFiber R false)) :
    (Nat.card (NoncanonicalProfileProduct p) : ℝ) ≤
      4 * exceptionalIncidenceSum R (p.val.1.1.1.1+p.val.1.2) := by
  classical
  let f := evenCriticalBinaryQuotient p
  let κ := evenCriticalKernelEquiv p
  let e := evenCriticalQuotientChart p
  let q := evenCriticalQuadratics p
  let encode (J : NoncanonicalProfileProduct p) : fullNoncanonicalSubgroups f e := by
    let U := AddSubgroup.toZModSubmodule 2 (AddSubgroup.toSubgroup.symm (J.val.map f))
    have hU : J.val.map f = U.toAddSubgroup.toSubgroup := by
      dsimp only [U]
      rw [AddSubgroup.toZModSubmodule_toAddSubgroup, AddSubgroup.toSubgroup.apply_symm_apply]
    refine ⟨J.val, ?_, U, hU, evenCriticalBinaryImage_full p J.val J.property.1 U hU⟩
    rw [evenCriticalBinaryQuotient_ker p]
    exact J.property.2
  have hinj : Function.Injective encode := fun _ _ h => Subtype.ext
    (congrArg (fun v : fullNoncanonicalSubgroups f e => v.val) h)
  have hsq (g : ProfileActionProduct p) : binaryQuadraticSquareCoordinate f κ g =
      fun i => q i ((e (f g).toAdd).2 i) := by
    apply Multiplicative.ofAdd.injective
    apply κ.injective
    change κ (κ.symm ⟨g^2, binaryQuadraticSquare_mem_ker f g⟩) = κ (Multiplicative.ofAdd _)
    rw [κ.apply_symm_apply]
    exact Subtype.ext (evenCriticalKernelEquiv_square p g).symm
  have hphys : (Nat.card (fullNoncanonicalSubgroups f e) : ℝ) ≤ weightedIncidenceSum e q := by
    exact card_fullNoncanonicalBinarySubgroup_le (ι := EvenQuadraticBlock p) f κ e q hsq
  have hcount := weightedIncidenceSum_le_exceptionalIncidenceSum e q
    (fun i => profile_quadratic_block_two_le_rank i.val.1 i.property) (evenCriticalQuadratics_fibre_bound p)
  rw [← Nat.card_eq_fintype_card, card_evenQuadraticBlock] at hcount
  have hencode : (Nat.card (NoncanonicalProfileProduct p) : ℝ) ≤
      Nat.card (fullNoncanonicalSubgroups f e) := by
    exact_mod_cast Nat.card_le_card_of_injective encode hinj
  exact hencode.trans (hphys.trans hcount)

/-- The physical incidence bound for every native even profile. -/
theorem evenCriticalPhysicalIncidenceBound : EvenCriticalPhysicalIncidenceBound :=
  ⟨4, by norm_num, fun _ p => card_even_noncanonical_profile_product_le p⟩

/-- The ratio of native even critical subgroups outside the canonical embedding
decays exponentially. -/
theorem even_noncanonical_realized_profile_tail :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
      subgroupFamilyRatio (2*R) (fun H => HasRealizedCriticalProfile (2*R) H ∧
        H ∉ Set.range (configurationEmbedding (2*R))) ≤ K*(2:ℝ)^(-(1/64:ℝ)*R) :=
  even_realized_critical_noncanonical_tail evenCriticalPhysicalIncidenceBound

/-- The even critical tail meets every fixed polynomial placement budget. -/
theorem even_noncanonical_realized_profile_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => HasRealizedCriticalProfile n H ∧
        H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨C,hC,hTail⟩ := even_noncanonical_realized_profile_tail
  refine ⟨C*(2:ℝ)^(2*k), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    change b ≤ n/2
    omega
  filter_upwards [ht.eventually hTail, ht.eventually
    (eventually_shifted_pow_le_mul_two_rpow 1 k (show (0:ℝ) < 1/64 by norm_num))]
    with n hcount hpoly
  intro hn
  let a := n/2
  have hn' : 2*a = n := by obtain ⟨d,hd⟩ := hn; dsimp [a]; omega
  have hratio : subgroupFamilyRatio n (fun H => HasRealizedCriticalProfile n H ∧
      H ∉ Set.range (configurationEmbedding n)) ≤ C*(2:ℝ)^(-(1/64:ℝ)*a) := by
    change subgroupFamilyRatio (2*a) (fun H => HasRealizedCriticalProfile (2*a) H ∧
      H ∉ Set.range (configurationEmbedding (2*a))) ≤ C*(2:ℝ)^(-(1/64:ℝ)*a) at hcount
    let Q (m : ℕ) := subgroupFamilyRatio m (fun H => HasRealizedCriticalProfile m H ∧
      H ∉ Set.range (configurationEmbedding m))
    change Q n ≤ _
    exact (congrArg Q hn').symm.trans_le hcount
  have hpower : ((n+1:ℕ):ℝ)^k ≤ (2:ℝ)^k*((a+1:ℕ):ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (show n+1 ≤ 2*(a+1) by omega)) k
  have hpoly' : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/64:ℝ)/2)*a) := by
    have h : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤
        ((1+1:ℕ):ℝ)^k*(2:ℝ)^((1/64:ℝ)*a/2)*(2:ℝ)^(-(1/64:ℝ)*a) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/64:ℝ)*a/2+-(1/64:ℝ)*a = -((1/64:ℝ)/2)*a by ring] at h
  have hhalf : (2:ℝ)^(-((1/64:ℝ)/2)*a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤ (2:ℝ)^k :=
    hpoly'.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (C*(2:ℝ)^(-(1/64:ℝ)*a))*((2:ℝ)^k*((a+1:ℕ):ℝ)^k) :=
      mul_le_mul hratio hpower (by positivity) (by positivity)
    _ = C*(2:ℝ)^k*(((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a)) := by ring
    _ ≤ C*(2:ℝ)^k*(2:ℝ)^k := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [two_mul, pow_add, mul_assoc]

end Erdos1162

/-- info: 'Erdos1162.even_noncanonical_realized_profile_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.even_noncanonical_realized_profile_tail
