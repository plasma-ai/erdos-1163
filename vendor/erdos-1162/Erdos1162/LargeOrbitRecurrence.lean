module

public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.LargeWidthBenchmark
public import Erdos1162.TransitiveSubgroupCount
public import Erdos1162.BoundedRankSubgroups
public import Erdos1162.SubquadraticExponent
public import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Recurrence for large transitive orbits

If deletion at each sufficiently large width `w` compares to degree `b+v(w)` with `v(w) < w`, at
cost `C·2^{-w(b+w)/256}`, `large_width_recurrence` gives a cutoff above which the combined family
ratio is eventually at most `C·2^{-n/256}/n` times the sum of earlier total ratios. A subquadratic
census and the eventual half-width comparison `LargeTransitiveComparisonFor` give this row for
selected transitive actions or all transitive actions.
`transitive_orbit_recurrence_of_primitive_and_imprimitive` combines the two cases by adding their
constants.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

/-- A transitive local action in the specified family occurs on a labelled support. -/
def HasTransitiveOrbitWith {n : ℕ} (w : ℕ) (P : Subgroup (Perm (Fin w)) → Prop)
    (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin w)), (MulAction.IsPretransitive U (Fin w) ∧ P U) ∧
    ∃ u, InducesLocalAction H u U

/-- Aggregate uniform deletion over all sufficiently large support widths. -/
theorem large_width_recurrence
    (P : (n w : ℕ) → Subgroup (Perm (Fin n)) → Prop) (v : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ w : ℕ in atTop, v w < w ∧ ∀ b : ℕ,
      subgroupFamilyRatio (b+w) (P (b+w) w) ≤
        C*(2:ℝ)^(-(w:ℝ)*(b+w)/256)*subgroupFamilyRatio (b+v w) (fun _ => True)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, P n w H) ≤
      C*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  obtain ⟨W₀,h₀⟩ := eventually_atTop.mp h
  let W := max W₀ 2
  have hW : 2 ≤ W := le_max_right ..
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^2*(2:ℝ)^(-(n:ℝ)/256)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2
      (Real.log 2/256) (by positivity)).comp tendsto_natCast_atTop_atTop
    convert ht using 1
    funext n
    simp only [Function.comp_apply,Real.rpow_two]
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 2
    ring
  refine ⟨W, ?_⟩
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 1] with n hdec hpos
  let X := {H : Subgroup (Perm (Fin n)) // ∃ w ∈ Finset.Icc W n, P n w H}
  let A (b : Fin n) := {H : Subgroup (Perm (Fin n)) // W ≤ n-b.val ∧ P n (n-b.val) H}
  let mark (H : X) : Σ b : Fin n, A b := by
    let w := H.property.choose
    have hw : w ∈ Finset.Icc W n := H.property.choose_spec.1
    have hl := (Finset.mem_Icc.mp hw).1
    have hu := (Finset.mem_Icc.mp hw).2
    have hp : P n w H.val := H.property.choose_spec.2
    exact ⟨⟨n-w,by omega⟩,H.val,by simpa only [Nat.sub_sub_self hu] using And.intro hl hp⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ b : Fin n, A b => x.2.val) h)
  have hcard : (Nat.card X:ℝ) ≤ ∑ b : Fin n, (Nat.card (A b):ℝ) := by
    have ht := Nat.card_le_card_of_injective mark hi
    rw [Nat.card_sigma] at ht
    exact_mod_cast ht
  let S := ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => familyRatio_nonneg ..)
  let coeff := C*(2:ℝ)^(-(n:ℝ)/256)/(n:ℝ)^2
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hrow (b : Fin n) : (Nat.card (A b):ℝ)/subgroupCountBenchmark n ≤ coeff*S := by
    let w := n-b.val
    have he : b.val+w = n := Nat.add_sub_of_le b.isLt.le
    by_cases hw : W ≤ w
    · have htwo := hW.trans hw
      obtain ⟨hv,hb⟩ := h₀ w ((le_max_left ..).trans hw)
      have hm : b.val+v w < n := by omega
      have hsum : subgroupFamilyRatio (b.val+v w) (fun _ => True) ≤ S :=
        Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
          (fun i _ => familyRatio_nonneg i _) (Finset.mem_range.mpr hm)
      have hexp : (2:ℝ)^(-(w:ℝ)*n/256) ≤ (2:ℝ)^(-(n:ℝ)/256)/(n:ℝ)^2 := by
        have htwo' : (2:ℝ) ≤ w := by exact_mod_cast htwo
        have hdec' : (2:ℝ)^(-(n:ℝ)/256) ≤ 1/(n:ℝ)^2 := by
          apply (le_div_iff₀ (by positivity)).mpr
          rw [mul_comm]
          exact hdec.le
        calc
          _ ≤ (2:ℝ)^(-(n:ℝ)/256+ -(n:ℝ)/256) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by nlinarith only [mul_le_mul_of_nonneg_right htwo' hn.le])
          _ ≤ _ := by
            rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
            have h := mul_le_mul_of_nonneg_left hdec'
              (show (0:ℝ) ≤ (2:ℝ)^(-(n:ℝ)/256) by positivity)
            simpa only [← mul_div_assoc,mul_one] using h
      have hcoef' : C*(2:ℝ)^(-(w:ℝ)*n/256) ≤ coeff := by
        simpa only [coeff,mul_div_assoc] using mul_le_mul_of_nonneg_left hexp hC
      have hbase := hb b.val
      rw [he,show (b.val:ℝ)+w = n by exact_mod_cast he] at hbase
      change subgroupFamilyRatio n (fun H => W ≤ w ∧ P n w H) ≤ _
      exact (familyRatio_mono n (fun _ h => h.2)).trans
        (hbase.trans (mul_le_mul hcoef' hsum (familyRatio_nonneg ..) hcoeff))
    · let : IsEmpty (A b) := ⟨fun x => hw x.property.1⟩
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
      exact mul_nonneg hcoeff hS
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hcard (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun b _ => hrow b)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [coeff,S]
  field_simp

/-- Pointwise comparison over every exterior, with the comparator on half
the local labels and independent of the exterior group. -/
def LargeTransitiveComparisonFor (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) : Prop :=
  ∀ᶠ w : ℕ in atTop, ∀ (b : ℕ) (U : Subgroup (Perm (Fin w))),
    MulAction.IsPretransitive U (Fin w) → P w U →
    ∃ L : Subgroup (Perm (Fin (w/2))), ∀ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J U) ≤ 2^(w*(b+w)/1024) * Nat.card (OrbitQuotientMap J L)

/-- A uniform local comparison and subquadratic labelled census give the
large-orbit recurrence for the selected family. -/
theorem transitive_orbit_recurrence_for (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (hcount : HasSubquadraticExponent (fun w =>
      Nat.card {U : Subgroup (Perm (Fin w)) // MulAction.IsPretransitive U (Fin w) ∧ P w U}))
    (hcomp : LargeTransitiveComparisonFor P) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbitWith w (P w) H) ≤
        (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  obtain ⟨B,_,hB⟩ := hcount (1/2048) (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_ge B
  simpa only [one_mul] using large_width_recurrence
    (fun _ w => HasTransitiveOrbitWith w (P w)) (fun w => w/2) (C := 1) (by norm_num) (by
      filter_upwards [large_width_marked_count_ratio,hcomp,eventually_ge_atTop (2048*(k+1))] with w hrow hc hw
      refine ⟨by omega,fun b => ?_⟩
      let A := Finset.univ.filter
        (fun U : Subgroup (Perm (Fin w)) => MulAction.IsPretransitive U (Fin w) ∧ P w U)
      let D := 2^(w*(b+w)/1024)
      have ha : A.card = Nat.card {U : Subgroup (Perm (Fin w)) //
          MulAction.IsPretransitive U (Fin w) ∧ P w U} := by
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      have hB' : B ≤ (2:ℝ)^((w:ℝ)^2/2048) := by
        have hpow : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
        apply (hk.trans hpow).trans
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hl : (2048:ℝ)*(k+1) ≤ w := by exact_mod_cast hw
        have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
        nlinarith only [hl,mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) w)]
      have hA : (A.card:ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/1024) := by
        rw [ha]
        apply (hB w).trans ((mul_le_mul_of_nonneg_right hB' (by positivity)).trans ?_)
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) w)]
      have hD : (D:ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/1024) := by
        dsimp only [D]
        rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast (2:ℝ) (w*(b+w)/1024)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).mpr
        exact_mod_cast Nat.div_mul_le_self (w*(b+w)) 1024
      have hcost : ((A.card*D : ℕ):ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/512) := by
        rw [Nat.cast_mul]
        apply (mul_le_mul hA hD (Nat.cast_nonneg _) (by positivity)).trans_eq
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      have hcompare (U : Subgroup (Perm (Fin w))) (hU : U ∈ A) := by
        have hu := (Finset.mem_filter.mp hU).2
        exact hc b U hu.1 hu.2
      have hr := hrow b (w/2) (A.card*D)
        {H : Subgroup (Perm (Fin (b+w))) // HasLocalActionIn A H}
        (by omega) hcost (card_compared_local_actions_le A hcompare)
      simpa only [one_mul,subgroupFamilyRatio,HasTransitiveOrbitWith,HasLocalActionIn,
        A,Finset.mem_filter,Finset.mem_univ,true_and] using hr)

/-- The recurrence required by the ordinary coarse-count bootstrap follows
from the census and comparison for all transitive local actions. -/
theorem transitive_orbit_recurrence_of_comparison
    (hcount : HasSubquadraticExponent (fun w => Nat.card (transitiveSubgroups w)))
    (hcomp : LargeTransitiveComparisonFor (fun _ _ => True)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  simpa only [HasTransitiveOrbitWith,HasTransitiveOrbit,and_true] using
    transitive_orbit_recurrence_for (fun _ _ => True)
      (by simpa only [transitiveSubgroups,Set.coe_ofPred,and_true] using hcount) hcomp

/-- Primitive and imprimitive deletion rows with a uniform exponential rate
give one row for every sufficiently large transitive orbit. -/
theorem transitive_orbit_recurrence_of_primitive_and_imprimitive
    (Wp Wi : ℕ) (Cp Ci : ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc Wp n,
      HasTransitiveOrbitWith w (fun U => MulAction.IsPreprimitive U (Fin w)) H) ≤
        Cp*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True))
    (hi : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc Wi n,
      HasTransitiveOrbitWith w (fun U => ¬MulAction.IsPreprimitive U (Fin w)) H) ≤
        Ci*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc (max Wp Wi) n, HasTransitiveOrbit w H) ≤
        (Cp+Ci)*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  filter_upwards [hp,hi] with n hpn hin
  let P (H : Subgroup (Perm (Fin n))) : Prop := ∃ w ∈ Finset.Icc Wp n,
    HasTransitiveOrbitWith w (fun U => MulAction.IsPreprimitive U (Fin w)) H
  let Q (H : Subgroup (Perm (Fin n))) : Prop := ∃ w ∈ Finset.Icc Wi n,
    HasTransitiveOrbitWith w (fun U => ¬MulAction.IsPreprimitive U (Fin w)) H
  have hle : subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc (max Wp Wi) n,
      HasTransitiveOrbit w H) ≤ subgroupFamilyRatio n (fun H => P H ∨ Q H) := by
    apply familyRatio_mono
    rintro H ⟨w,hw,U,ht,u,hu⟩
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hw
    by_cases ha : MulAction.IsPreprimitive U (Fin w)
    · exact Or.inl ⟨w,Finset.mem_Icc.mpr ⟨(le_max_left ..).trans hlo,hhi⟩,U,⟨ht,ha⟩,u,hu⟩
    · exact Or.inr ⟨w,Finset.mem_Icc.mpr ⟨(le_max_right ..).trans hlo,hhi⟩,U,⟨ht,ha⟩,u,hu⟩
  apply hle.trans
  rw [← familyRatio_split n (fun H => P H ∨ Q H) P]
  apply (add_le_add ((familyRatio_mono n (fun _ h => h.2)).trans hpn)
    ((familyRatio_mono n (fun _ h => h.1.resolve_left h.2)).trans hin)).trans_eq
  ring

end Erdos1162

/-- info: 'Erdos1162.large_width_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_width_recurrence

/-- info: 'Erdos1162.transitive_orbit_recurrence_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_orbit_recurrence_for

/-- info: 'Erdos1162.transitive_orbit_recurrence_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_orbit_recurrence_of_comparison

/-- info: 'Erdos1162.transitive_orbit_recurrence_of_primitive_and_imprimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_orbit_recurrence_of_primitive_and_imprimitive
