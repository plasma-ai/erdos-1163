module

public import Erdos1162.OddCriticalTail
public import Erdos1162.OddCriticalOrbitRecognition

/-!
# Polynomial bounds for odd noncanonical critical profiles

`odd_noncanonical_realized_profile_polynomial` shows that in odd degree the subgroups with a
realized critical profile outside the configuration embedding have family ratio eventually at most
`K/(n+1)^k`, for every `k`. `odd_noncanonical_orbit_profile_polynomial` gives the same bound for
subgroups outside the configuration embedding that satisfy `HasOddCriticalOrbitCharts`.
-/

@[expose] public section
open Equiv Filter
namespace Erdos1162

/-- The odd critical tail meets every fixed polynomial placement budget. -/
theorem odd_noncanonical_realized_profile_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      subgroupFamilyRatio n (fun H => HasRealizedCriticalProfile n H ∧
        H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨C,hC,hTail⟩ := odd_noncanonical_realized_profile_tail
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
  have hn' : 2*a+1 = n := by obtain ⟨d,hd⟩ := hn; dsimp [a]; omega
  have hratio : subgroupFamilyRatio n (fun H => HasRealizedCriticalProfile n H ∧
      H ∉ Set.range (configurationEmbedding n)) ≤ C*(2:ℝ)^(-(1/64:ℝ)*a) := by
    change subgroupFamilyRatio (2*a+1) (fun H => HasRealizedCriticalProfile (2*a+1) H ∧
      H ∉ Set.range (configurationEmbedding (2*a+1))) ≤ C*(2:ℝ)^(-(1/64:ℝ)*a) at hcount
    let Q (m : ℕ) := subgroupFamilyRatio m (fun H => HasRealizedCriticalProfile m H ∧
      H ∉ Set.range (configurationEmbedding m))
    change Q n ≤ _
    exact (congrArg Q hn').symm.trans_le hcount
  have hpower : ((n+1:ℕ):ℝ)^k ≤ (2:ℝ)^k*((a+1:ℕ):ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (show n+1 ≤ 2*(a+1) by omega)) k
  have hhalf : (2:ℝ)^(-((1/64:ℝ)/2)*a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hpoly' : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/64:ℝ)/2)*a) := by
    have h := mul_le_mul_of_nonneg_right
      (show ((a+1:ℕ):ℝ)^k ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^((1/64:ℝ)*a/2) from hpoly)
      (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/64:ℝ)*a))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/64:ℝ)*a/2+-(1/64:ℝ)*a = -((1/64:ℝ)/2)*a by ring] at h
  have hp : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤ (2:ℝ)^k :=
    hpoly'.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (C*(2:ℝ)^(-(1/64:ℝ)*a))*((2:ℝ)^k*((a+1:ℕ):ℝ)^k) :=
      mul_le_mul hratio hpower (by positivity) (by positivity)
    _ = C*(2:ℝ)^k*(((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a)) := by ring
    _ ≤ C*(2:ℝ)^k*(2:ℝ)^k := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [two_mul, pow_add, mul_assoc]

/-- The odd critical family specified on actual orbits satisfies every fixed
polynomial bound outside the canonical configuration embedding. -/
theorem odd_noncanonical_orbit_profile_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      subgroupFamilyRatio n (fun H => HasOddCriticalOrbitCharts H ∧
        H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨K,hK,h⟩ := odd_noncanonical_realized_profile_polynomial k
  refine ⟨K,hK, ?_⟩
  filter_upwards [h] with n h
  intro hn
  apply le_trans ?_ (h hn)
  rw [subgroupFamilyRatio, subgroupFamilyRatio]
  apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
  let f (H : {H : Subgroup (Perm (Fin n)) // HasOddCriticalOrbitCharts H ∧
      H ∉ Set.range (configurationEmbedding n)}) :
      {H : Subgroup (Perm (Fin n)) // HasRealizedCriticalProfile n H ∧
        H ∉ Set.range (configurationEmbedding n)} :=
    ⟨H.val, hasRealizedCriticalProfile_of_oddOrbitCharts H.val hn H.property.1, H.property.2⟩
  exact_mod_cast Nat.card_le_card_of_injective f
    (fun _ _ he => Subtype.ext (congrArg (fun v => v.val) he))

end Erdos1162

/-- info: 'Erdos1162.odd_noncanonical_orbit_profile_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.odd_noncanonical_orbit_profile_polynomial
