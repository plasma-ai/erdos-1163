module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.OrbitDeletion
public import Erdos1162.RemainderCount
public import Erdos1162.QuotientMapMomentBound

/-!
# Recurrence from a strict-width quotient-map comparison

Assume the number of subgroups of `S_n` is eventually at most `2^((1/16 + δ) n²)` for every `δ > 0`.
If `U ≤ S_w` and `L₀ ≤ S_v` satisfy
`|OrbitQuotientMap J U| ≤ D (b+1)^d 2^(η b) |OrbitQuotientMap J L₀|` for all large `b` and all
`J ≤ S_b`, with `η + v/8 < ⌊w/2⌋/4`, then `strict_width_quotient_comparison_recurrence` bounds, for
all large `b`, the family ratio of subgroups inducing `U` in degree `b + w` by `K 2^(-c b)` times
the subgroup ratio in degree `b`, where `c = (⌊w/2⌋/4 - η - v/8)/6`. The additive version allows an
extra term `A 2^(γ b)` with `γ < ⌊w/2⌋/4`, at the rate `min(c, (⌊w/2⌋/4 - γ)/2)`.
-/

public section

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "ordinarySubgroupRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n

/-- A fixed comparison action and a strict combined degree and fibre
margin give a forward recurrence over all labelled placements. -/
theorem strict_width_quotient_comparison_recurrence_additive
    (w v d : ℕ) (U : Subgroup (Perm (Fin w))) (L₀ : Subgroup (Perm (Fin v)))
    (D η A γ : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hγ : γ < ((w/2:ℕ):ℝ)/4) (hgap : η+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4)
    (hweight : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*((b+1:ℕ):ℝ)^d*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L₀) + A*(2:ℝ)^(γ*b))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (subgroupCount n:ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(min ((((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6) ((((w/2:ℕ):ℝ)/4-γ)/2))*b)*ordinarySubgroupRatio b := by
  classical
  let σ := (((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/3
  let a := (v:ℝ)/8+σ
  let z := η+a+σ
  let M := max z γ
  let c := (((w/2:ℕ):ℝ)/4-M)/2
  let E := D*((2:ℝ)^d)
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have ha : (v:ℝ)/8 < a := lt_add_of_pos_right _ hσ
  have hz : z < ((w/2:ℕ):ℝ)/4 := by dsimp [z,a,σ]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hM : M < ((w/2:ℕ):ℝ)/4 := max_lt hz hγ
  have hc : 0 < c := by dsimp only [c]; linarith
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget w (E+A) M (add_nonneg hE hA) hM
  obtain ⟨ε,hε,hhot⟩ := exists_eventually_sum_card_orbitQuotientMap_le hcoarse v L₀ ha
  let e := min (ε/4) (1/64)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ ε/4 := min_le_left _ _
  have he₂ : e ≤ 1/64 := min_le_right _ _
  have hshift : Tendsto (fun b : ℕ => b+w) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun n => ⟨n,fun b hb => hb.trans (Nat.le_add_right _ _)⟩)
  have hlo : ∀ᶠ b : ℕ in atTop, (1/2:ℝ) ≤ ordinarySubgroupRatio b := by
    filter_upwards [subgroup_count_lower (1/2) (by norm_num)] with b hb
    apply (le_div_iff₀ (subgroupCountBenchmark_pos b)).mpr
    rw [← card_configuration_eq_benchmark]
    simpa only [show (1-1/2:ℝ)=1/2 by norm_num] using hb
  have hrate : min ((((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6) ((((w/2:ℕ):ℝ)/4-γ)/2) = c := by
    dsimp only [c,M,z,a,σ]
    by_cases h : z ≤ γ
    · rw [max_eq_right (by dsimp [z,a,σ] at h; exact h), min_eq_right (by dsimp [z,a,σ] at h; linarith)]
    · rw [max_eq_left (by dsimp [z,a,σ] at h; linarith), min_eq_left (by dsimp [z,a,σ] at h; linarith)]
      ring
  rw [hrate]
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [hweight,hcold,hhot,strict_width_quadratic_expense w d D η e hD he,
    eventually_shifted_pow_le_mul_two_rpow 1 d hσ,
    hshift.eventually (subgroupCountBenchmark_eventually_ge_quadratic he),
    hlo,eventually_ge_atTop ⌈c/e⌉₊] with b hweight hcold hhot hbudget hpoly hbench hlo hb
  rw [Nat.cast_sum,Finset.sum_filter] at hhot
  replace hpoly : ((b+1:ℕ):ℝ)^d*(2:ℝ)^(-σ*b) ≤ ((1+1:ℕ):ℝ)^d*(2:ℝ)^(-(σ/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-σ*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show σ*b/2+-σ*b = -(σ/2)*b by ring] at h
  let W := D*((b+1:ℕ):ℝ)^d*(2:ℝ)^(η*b)
  let t := (2:ℝ)^(a*b)
  let Exterior := Subgroup (Perm (Fin b))
  let weight (J : Exterior) : ℝ := Nat.card (OrbitQuotientMap J L₀)
  let hot (J : Exterior) : ℝ := if t ≤ weight J then weight J else 0
  let S := ∑ J : Exterior, hot J
  let L := ((b+w).descFactorial w:ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcount : (∑ J : Exterior, (Nat.card (OrbitQuotientMap J U):ℝ)) ≤
      (W*t+A*(2:ℝ)^(γ*b))*subgroupCount b + W*S := by
    calc
      _ ≤ ∑ J : Exterior, (W*(t+hot J)+A*(2:ℝ)^(γ*b)) := by
        apply Finset.sum_le_sum
        intro J _
        apply (hweight J).trans
        apply add_le_add _ (le_refl _)
        apply mul_le_mul_of_nonneg_left _ hW
        change weight J ≤ t+hot J
        dsimp only [hot]
        split_ifs with h
        · exact le_add_of_nonneg_left ht
        · exact le_trans (le_of_not_ge h) (by rw [add_zero])
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,
          ← Nat.card_eq_fintype_card]
        change W*((subgroupCount b:ℝ)*t+S) + (subgroupCount b:ℝ)*(A*(2:ℝ)^(γ*b)) = _
        ring
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
      L*((W*t+A*(2:ℝ)^(γ*b))*subgroupCount b + W*S) := by
    apply (Nat.cast_le.mpr (card_subgroups_with_local_action_le_sum b w U)).trans
    push_cast
    have hlabels : @Finset.univ Exterior SetLike.instFintype = Finset.univ := by
      ext J
      simp
    change L*(∑ J ∈ @Finset.univ Exterior SetLike.instFintype,
      (Nat.card (OrbitQuotientMap J U):ℝ)) ≤ _
    rw [hlabels]
    exact mul_le_mul_of_nonneg_left hcount hL
  have hcost : W*t ≤ E*(2:ℝ)^(z*b) := by
    have hδpow : (2:ℝ)^(-(σ/2)*b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg b))
    have hpoly' : ((b+1:ℕ):ℝ)^d*(2:ℝ)^(-σ*b) ≤ (2:ℝ)^d := by
      apply hpoly.trans
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using
        mul_le_of_le_one_right (show (0:ℝ) ≤ ((1+1:ℕ):ℝ)^d by positivity) hδpow
    have hpow : (2:ℝ)^(η*b)*(2:ℝ)^(a*b) = (2:ℝ)^(-σ*b)*(2:ℝ)^(z*b) := by
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      congr 1
      dsimp [z]
      ring
    calc
      _ = D*(((b+1:ℕ):ℝ)^d*((2:ℝ)^(η*b)*(2:ℝ)^(a*b))) := by dsimp [W,t]; ring
      _ = D*(((b+1:ℕ):ℝ)^d*(2:ℝ)^(-σ*b))*(2:ℝ)^(z*b) := by rw [hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly' hD) (by positivity)
  have hlow : L*((W*t+A*(2:ℝ)^(γ*b))*subgroupCount b)/subgroupCountBenchmark (b+w) ≤
      K*(2:ℝ)^(-c*b)*ordinarySubgroupRatio b := by
    have hx (r : ℝ) (hr : r ≤ M) : (2:ℝ)^(r*b) ≤ (2:ℝ)^(M*b) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg b))
    have htotal : W*t+A*(2:ℝ)^(γ*b) ≤ (E+A)*(2:ℝ)^(M*b) := by
      rw [add_mul]
      exact add_le_add (hcost.trans (mul_le_mul_of_nonneg_left (hx z (le_max_left ..)) hE))
        (mul_le_mul_of_nonneg_left (hx γ (le_max_right ..)) hA)
    have hm : L*((W*t+A*(2:ℝ)^(γ*b))*subgroupCount b) ≤ L*((E+A)*(2:ℝ)^(M*b)*subgroupCount b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htotal (by positivity)) hL
    exact (div_le_div_of_nonneg_right hm (subgroupCountBenchmark_pos _).le).trans
      (by simpa only [L,mul_assoc] using hcold)
  have hhigh : L*(W*S)/subgroupCountBenchmark (b+w) ≤ (2:ℝ)^(-e*(b:ℝ)^2) := by
    have hh : S ≤ (2:ℝ)^((1/16-ε)*(b:ℝ)^2) := hhot
    have hexpense : L*W ≤ (2:ℝ)^(e*(b:ℝ)^2) := by simpa only [L,W,mul_assoc] using hbudget
    have heDegree : (b:ℝ)^2 ≤ ((b+w:ℕ):ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_right b w) 2
    have heScale : (1/16-e)*(b:ℝ)^2 ≤ (1/16-e)*((b+w:ℕ):ℝ)^2 :=
      mul_le_mul_of_nonneg_left heDegree (by linarith only [he₂])
    have hεScale : (4*e)*(b:ℝ)^2 ≤ ε*(b:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [he₁]) (by positivity)
    apply (div_le_iff₀ (subgroupCountBenchmark_pos _)).mpr
    calc
      _ ≤ (2:ℝ)^(e*(b:ℝ)^2)*(2:ℝ)^((1/16-ε)*(b:ℝ)^2) := by
        rw [← mul_assoc]
        exact mul_le_mul hexpense hh (by dsimp [S]; positivity) (by positivity)
      _ ≤ (2:ℝ)^(-e*(b:ℝ)^2)*(2:ℝ)^((1/16-e)*((b+w:ℕ):ℝ)^2) := by
        rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [heScale,hεScale,mul_nonneg he.le (sq_nonneg (b:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbench (by positivity)
  have hh' : (2:ℝ)^(-e*(b:ℝ)^2) ≤ 2*(2:ℝ)^(-c*b)*ordinarySubgroupRatio b := by
    have hcmp : c/e ≤ (b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hb)
    have hlin : c ≤ (b:ℝ)*e := (div_le_iff₀ he).mp hcmp
    have hpow : (2:ℝ)^(-e*(b:ℝ)^2) ≤ (2:ℝ)^(-c*b) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg (α := ℝ) b)]
    have h := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2*(2:ℝ)^(-c*b))
    exact hpow.trans (by nlinarith only [h])
  have hsum : L*((W*t+A*(2:ℝ)^(γ*b))*subgroupCount b + W*S)/subgroupCountBenchmark (b+w) ≤
      (K+2)*(2:ℝ)^(-c*b)*ordinarySubgroupRatio b := by
    rw [mul_add,add_div]
    calc
      _ ≤ K*(2:ℝ)^(-c*b)*ordinarySubgroupRatio b + 2*(2:ℝ)^(-c*b)*ordinarySubgroupRatio b :=
        add_le_add hlow (hhigh.trans hh')
      _ = _ := by ring
  rw [subgroupFamilyRatio]
  exact (div_le_div_of_nonneg_right hmark (subgroupCountBenchmark_pos _).le).trans hsum

/-- A fixed comparison action and a strict combined degree and fibre
margin give a forward recurrence over all labelled placements. -/
theorem strict_width_quotient_comparison_recurrence
    (w v d : ℕ) (U : Subgroup (Perm (Fin w))) (L₀ : Subgroup (Perm (Fin v)))
    (D η : ℝ) (hD : 0 ≤ D) (hgap : η+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4)
    (hweight : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*((b+1:ℕ):ℝ)^d*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L₀))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (subgroupCount n:ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-((((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6)*b)*ordinarySubgroupRatio b := by
  have hγ : η+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4 := hgap
  have h := strict_width_quotient_comparison_recurrence_additive w v d U L₀ D η 0
    (η+(v:ℝ)/8) hD le_rfl hγ hgap (by simpa only [zero_mul,add_zero] using hweight) hcoarse
  have hmin : ((((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6) ≤ (((w/2:ℕ):ℝ)/4-(η+(v:ℝ)/8))/2 := by linarith
  simpa only [min_eq_left hmin] using h

end Erdos1162

/-- info: 'Erdos1162.strict_width_quotient_comparison_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.strict_width_quotient_comparison_recurrence

/-- info: 'Erdos1162.strict_width_quotient_comparison_recurrence_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.strict_width_quotient_comparison_recurrence_additive
