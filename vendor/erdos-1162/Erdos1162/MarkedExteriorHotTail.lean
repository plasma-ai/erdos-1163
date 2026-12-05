module

public import Erdos1162.BenchmarkPointingGrowth
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.RemainderCount
public import Erdos1162.SmallOrbitDeletion
import Mathlib.Tactic.Ring

/-!
# Hot tail for marked local actions

Defines `MarkedLocalActionOver U P`, the subgroups inducing `U` whose exterior satisfies `P`. If for
some `ε > 0` the exteriors in `S_b` satisfying `P` eventually number at most `2^{(1/16-ε)b²}`, then
`marked_hot_ratio_eventually` bounds, for all large `b`, this family ratio by `2·2^{-b/64}` times
the subgroup count ratio at `b`, and `local_action_forward_row_of_cold_hot` combines it with a cold
comparison at a smaller degree to bound the family ratio of subgroups inducing `U`, for all large
`n` in both parities, by `K·2^{-n/256}/n` times the sum of earlier total ratios.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The original marked local action has an exterior satisfying the specified predicate. -/
def MarkedLocalActionOver {b w : ℕ} (U : Subgroup (Perm (Fin w)))
    (P : Subgroup (Perm (Fin b)) → Prop) (H : Subgroup (Perm (Fin (b+w)))) : Prop :=
  ∃ u, ∃ hu : InducesLocalAction H u U, P (inducedExterior u U ⟨H,hu⟩)

private theorem marked_hot_count_le {w : ℕ} (b : ℕ) (U : Subgroup (Perm (Fin w)))
    (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // MarkedLocalActionOver U P H} ≤
      (b+w).descFactorial w*(2^(Nat.card U*(b+2*Nat.card U))*
        Nat.card {J : Subgroup (Perm (Fin b)) // P J}) := by
  classical
  let d := Nat.card U
  let Hot := {J : Subgroup (Perm (Fin b)) // P J}
  let : Fintype Hot := Fintype.ofFinite _
  have hU : Nat.card U ≤ 2^d := (show d < 2^d from Nat.lt_two_pow_self).le
  have hsum : (∑ J : Hot, Nat.card (OrbitQuotientMap J.val U)) ≤
      2^(d*(b+2*d))*Nat.card Hot := by
    calc
      _ ≤ ∑ _ : Hot, 2^(d*(b+2*d)) :=
        Finset.sum_le_sum (fun J _ => small_orbit_quotient_maps_le J.val U hU)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
        simp only [Nat.cast_id,mul_comm]
  exact (card_subgroups_with_local_action_over_le_sum b w U P).trans
    (Nat.mul_le_mul_left _ hsum)

/-- The hot weighted tail is small after dividing by the actual benchmark. -/
theorem marked_hot_ratio_eventually {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (htail : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card {J : Subgroup (Perm (Fin b)) // P b J}:ℝ) ≤ (2:ℝ)^((1/16-ε)*(b:ℝ)^2)) :
    ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+w) (MarkedLocalActionOver U (P b)) ≤
      2*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio b := by
  let d := Nat.card U
  obtain ⟨ε,hε,hhot⟩ := htail
  let e := min (ε/4) (1/64)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ ε/4 := min_le_left _ _
  have he₂ : e ≤ 1/64 := min_le_right _ _
  have hlo : ∀ᶠ b : ℕ in atTop, (1/2:ℝ) ≤ ordinaryRatio b := by
    filter_upwards [subgroup_count_lower (1/2) (by norm_num)] with b hb
    apply (le_div_iff₀ (subgroupCountBenchmark_pos b)).mpr
    rw [← card_configuration_eq_benchmark]
    simpa only [show (1-1/2:ℝ)=1/2 by norm_num] using hb
  filter_upwards [hhot,strict_width_quadratic_expense w 0 ((2:ℝ)^(2*d*d)) d e (by positivity) he,
    (tendsto_add_atTop_nat w).eventually (subgroupCountBenchmark_eventually_ge_quadratic he),
    hlo,eventually_ge_atTop ⌈(1/64:ℝ)/e⌉₊] with b hhot hbudget hbench hlo hb
  let Hot := {J : Subgroup (Perm (Fin b)) // P b J}
  have hpow : (2:ℝ)^(d*(b+2*d)) = (2:ℝ)^(2*d*d)*(2:ℝ)^((d:ℝ)*b) := by
    rw [show d*(b+2*d) = 2*d*d+d*b by ring,pow_add]
    congr 1
    rw [← Real.rpow_natCast,Nat.cast_mul]
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // MarkedLocalActionOver U (P b) H}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*(2:ℝ)^(d*(b+2*d))*Nat.card Hot := by
    have hh := (Nat.cast_le.mpr (marked_hot_count_le b U (P b)) :
      (Nat.card {H : Subgroup (Perm (Fin (b+w))) // MarkedLocalActionOver U (P b) H}:ℝ) ≤
      (((b+w).descFactorial w*(2^(d*(b+2*d))*Nat.card Hot):ℕ):ℝ))
    push_cast at hh
    simpa only [mul_assoc] using hh
  have hexpense : ((b+w).descFactorial w:ℝ)*(2:ℝ)^(d*(b+2*d)) ≤ (2:ℝ)^(e*(b:ℝ)^2) := by
    rw [hpow]
    simpa only [pow_zero,mul_one,mul_assoc] using hbudget
  have hdegree : (b:ℝ)^2 ≤ ((b+w:ℕ):ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_right b w) 2
  have hscale : (1/16-e)*(b:ℝ)^2 ≤ (1/16-e)*((b+w:ℕ):ℝ)^2 :=
    mul_le_mul_of_nonneg_left hdegree (by linarith only [he₂])
  have hres : (4*e)*(b:ℝ)^2 ≤ ε*(b:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [he₁]) (by positivity)
  have hquad : subgroupFamilyRatio (b+w) (MarkedLocalActionOver U (P b)) ≤ (2:ℝ)^(-e*(b:ℝ)^2) := by
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos _)).mpr
    calc
      _ ≤ (2:ℝ)^(e*(b:ℝ)^2)*(2:ℝ)^((1/16-ε)*(b:ℝ)^2) := hmark.trans
        (mul_le_mul hexpense hhot (by positivity) (by positivity))
      _ ≤ (2:ℝ)^(-e*(b:ℝ)^2)*(2:ℝ)^((1/16-e)*((b+w:ℕ):ℝ)^2) := by
        rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [hscale,hres,mul_nonneg he.le (sq_nonneg (b:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbench (by positivity)
  have hcmp : (1/64:ℝ)/e ≤ (b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hb)
  have hlin := (div_le_iff₀ he).mp hcmp
  have hexp : (2:ℝ)^(-e*(b:ℝ)^2) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg (α := ℝ) b)]
  have h := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2*(2:ℝ)^(-(1/64:ℝ)*b))
  exact (hquad.trans hexp).trans (by nlinarith only [h])

/-- A cold comparison at a strictly smaller degree and a quadratic hot
exterior bound give one forward row in both ambient parities. -/
theorem local_action_forward_row_of_cold_hot {w v : ℕ} (hv : v < w)
    (U : Subgroup (Perm (Fin w))) (Hot : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (htail : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card {J : Subgroup (Perm (Fin b)) // Hot b J}:ℝ) ≤ (2:ℝ)^((1/16-ε)*(b:ℝ)^2))
    (hcold : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (MarkedLocalActionOver U (fun J => ¬ Hot b J)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+v)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hcold⟩ := hcold
  have hhot := marked_hot_ratio_eventually U Hot htail
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hcold, (tendsto_sub_atTop_nat w).eventually hhot,
    eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hcold hhot hn hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  let P (H : Subgroup (Perm (Fin (b+w)))) := ∃ u, InducesLocalAction H u U
  let Cold := MarkedLocalActionOver U (fun J => ¬ Hot b J)
  have hcount : subgroupFamilyRatio (b+w) P ≤
      K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+v)+2*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio b := by
    have hcover (H : Subgroup (Perm (Fin (b+w)))) : P H ∧ ¬ Cold H → MarkedLocalActionOver U (Hot b) H := by
      rintro ⟨⟨u,hu⟩,hnot⟩
      refine ⟨u,hu,?_⟩
      by_contra hh
      exact hnot ⟨u,hu,hh⟩
    rw [← familyRatio_split (b+w) P Cold]
    exact add_le_add ((familyRatio_mono _ (fun _ h => h.2)).trans hcold)
      ((familyRatio_mono _ hcover).trans hhot)
  have hnb : b+w = n := by dsimp [b]; omega
  have hbn : b < n := by omega
  have hvn : b+v < n := by omega
  have hb : n ≤ 2*b := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum (m : ℕ) (hm : m < n) : ordinaryRatio m ≤ ∑ i ∈ Finset.range n, totalRatio i := by
    have he : ordinaryRatio m = totalRatio m := by simp [subgroupFamilyRatio]
    rw [he]
    exact Finset.single_le_sum (f := totalRatio) (fun i _ => familyRatio_nonneg i _)
      (Finset.mem_range.mpr hm)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hnpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  have hbound (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hm : m < n) :
      C*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio m ≤
        C*((2:ℝ)^(-(1/256:ℝ)*n)/n)*∑ i ∈ Finset.range n, totalRatio i :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hC) (hsum m hm)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le) (by positivity)
  unfold P at hcount
  rw [hnb] at hcount
  apply hcount.trans
  calc
    _ ≤ _ := add_le_add (hbound K hK (b+v) hvn) (hbound 2 (by norm_num) b hbn)
    _ = _ := by ring

/-- info: 'Erdos1162.marked_hot_ratio_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marked_hot_ratio_eventually

/-- info: 'Erdos1162.local_action_forward_row_of_cold_hot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_action_forward_row_of_cold_hot

end Erdos1162
