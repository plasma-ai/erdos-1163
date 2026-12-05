module

public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.BenchmarkQuadraticUpper
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.RemainderCount

/-!
# Coarse subgroup count from a large-orbit recurrence

Fix an orbit cutoff `T`. Assume that for every `ε > 0` the subgroups with all orbits smaller than
`T` eventually number at most `2^((1/16+ε)n²)`, and that the family ratio for an orbit of width in
`[T,n]` is eventually at most `C·2^(-n/256)/n` times the sum of the earlier total ratios, for some
`C ≥ 0`. Then `ordinary_coarse_count_of_large_orbit_row` bounds the total subgroup count by
`2^((1/16+δ)n²)` eventually for every `δ > 0`.
-/

public section

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

private theorem familyRatio_true_eq (n : ℕ) :
    subgroupFamilyRatio n (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n := by
  let e : {H : Subgroup (Perm (Fin n)) // True} ≃ Subgroup (Perm (Fin n)) :=
    ⟨Subtype.val,fun H => ⟨H,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  rw [subgroupFamilyRatio,Nat.card_congr e]

/-- A large-orbit recurrence transfers the coarse quadratic exponent at
fixed orbit cutoff to the count of all labelled subgroups. -/
theorem ordinary_coarse_count_of_large_orbit_row (T : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hLarge : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc T n, HasTransitiveOrbit w H) ≤
        C*(2:ℝ)^(-(n:ℝ)/256)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True))
    (hBounded : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Nat.card {H : Subgroup (Perm (Fin n)) // HasOrbitCutoff T H}:ℝ) ≤
        (2:ℝ)^((1/16+ε)*(n:ℝ)^2))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  let ε := δ/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  let a (n : ℕ) := subgroupFamilyRatio n (fun _ => True)
  let E (n : ℕ) := (2:ℝ)^((2*ε)*(n:ℝ)^2)
  let c (n : ℕ) := C*(2:ℝ)^(-(n:ℝ)/256)
  let L (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ w ∈ Finset.Icc T n, HasTransitiveOrbit w H
  have ha (n : ℕ) : 0 ≤ a n := familyRatio_nonneg ..
  have hcLim : Tendsto c atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num : (-(1/256):ℝ) < 0))).const_mul C
    simpa only [c,Function.comp_apply,mul_zero,
      show ∀ n : ℕ, -(n:ℝ)/256 = -(1/256:ℝ)*n from fun n => by ring] using h
  have hc : ∀ᶠ n : ℕ in atTop, c n ≤ 1/2 := (hcLim.eventually_lt_const (by norm_num)).mono
    fun _ h => h.le
  have hbounded : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ¬L n H) ≤ E n := by
    filter_upwards [subgroupCountBenchmark_eventually_ge_quadratic hε,hBounded ε hε] with n hbench hbound
    apply (familyRatio_mono n (fun H hH => orbitCutoff_of_no_large_transitiveOrbit H hH)).trans
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
    calc
      _ ≤ (2:ℝ)^((1/16+ε)*(n:ℝ)^2) := hbound
      _ = E n*(2:ℝ)^((1/16-ε)*(n:ℝ)^2) := by
        dsimp only [E]
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      _ ≤ E n*subgroupCountBenchmark n := mul_le_mul_of_nonneg_left hbench (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hLarge.and (hc.and (hbounded.and (eventually_ge_atTop 1))))
  let K := 2 + ∑ m ∈ Finset.range N, a m
  have hK : 2 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg (fun m _ => ha m))
  have hK0 : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 2).trans hK
  have hE (n : ℕ) : 1 ≤ E n := Real.one_le_rpow (by norm_num) (by positivity)
  have hEmono {m n : ℕ} (hm : m ≤ n) : E m ≤ E n := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    gcongr
  have hR (n : ℕ) : a n ≤ K*E n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : N ≤ n
      · obtain ⟨hbig,hhalf,hsmall,hpos⟩ := hN n hn
        have hsum : (∑ m ∈ Finset.range n, a m) ≤ (n:ℝ)*(K*E n) := by
          calc
            _ ≤ ∑ _ ∈ Finset.range n, K*E n := Finset.sum_le_sum fun m hm =>
              (ih m (Finset.mem_range.mp hm)).trans (mul_le_mul_of_nonneg_left
                (hEmono (Finset.mem_range.mp hm).le) hK0)
            _ = _ := by simp
        have hbig' : subgroupFamilyRatio n (L n) ≤ c n*(K*E n) := by
          apply hbig.trans
          have hnreal : (n:ℝ) ≠ 0 := by positivity
          have hnonneg : 0 ≤ c n/n := by dsimp [c]; positivity
          calc
            _ ≤ c n/n*((n:ℝ)*(K*E n)) := mul_le_mul_of_nonneg_left hsum hnonneg
            _ = _ := by field_simp
        have hp := familyRatio_split n (fun _ => True) (L n)
        simp only [true_and] at hp
        change a n ≤ _
        rw [show a n = _ from hp.symm]
        have hE0 : 0 ≤ E n := zero_le_one.trans (hE n)
        have hhalf' := mul_le_mul_of_nonneg_right hhalf (mul_nonneg hK0 hE0)
        have hrest := mul_le_mul_of_nonneg_right hK hE0
        linarith only [hbig',hhalf',hsmall,hrest]
      · have hsum := Finset.single_le_sum (f := a)
          (fun m _ => ha m) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
        exact hsum.trans ((le_add_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)).trans
          (le_mul_of_one_le_right hK0 (hE n)))
  let M := max 1 ⌈Real.logb 2 K/ε⌉₊
  filter_upwards [subgroupCountBenchmark_eventually_le_quadratic hε,eventually_ge_atTop M] with n hb hn
  have hKpos : 0 < K := by linarith
  have hKn : K ≤ (2:ℝ)^(ε*(n:ℝ)^2) := by
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have hlog : Real.logb 2 K/ε ≤ n := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans hn)
    have hn' : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hn₁ (Nat.cast_nonneg n)]
    rw [← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hKpos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := (div_le_iff₀ hε).mp hlog
    nlinarith only [h,mul_le_mul_of_nonneg_left hn' hε.le]
  have ht : (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ K*E n*subgroupCountBenchmark n := by
    apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mp
    simpa only [a,familyRatio_true_eq] using hR n
  calc
    _ ≤ K*E n*subgroupCountBenchmark n := ht
    _ ≤ (2:ℝ)^(ε*(n:ℝ)^2)*E n*(2:ℝ)^((1/16+ε)*(n:ℝ)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hKn (by positivity)) hb
        (subgroupCountBenchmark_pos n).le (by positivity)
    _ = _ := by
      dsimp only [E]
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      dsimp [ε]
      ring

/-- info: 'Erdos1162.ordinary_coarse_count_of_large_orbit_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinary_coarse_count_of_large_orbit_row

end Erdos1162
