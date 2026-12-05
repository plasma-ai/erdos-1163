module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.MarkedComparator
public import Erdos1162.OrbitDeletion
public import Erdos1162.RemainderCount
import all Erdos1162.MarkedComparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward rows from additive five-point comparisons

Write `S(k)` for the subgroup count of `S_k`. If the marked count in degree `b+5` is at most
`(b+5)_5·(D·5^{⌊b/5⌋}·S(b) + E·S(b+v))` with `v ≤ 4`, `five_additive_count_forward_row` gives an
eventual forward row where `⌊(n-5+v)/2⌋ < ⌊n/2⌋`. The corresponding additive quotient-map comparison
gives eventual rows in both parities for `v ≤ 3`, in even degree for `v ≤ 4`, and a bound retaining
a marked predecessor for `v = 4`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem five_count_ratio_eq_total (n : ℕ) :
    (subgroupCount n:ℝ) / subgroupCountBenchmark n = totalRatio n := by
  simp [subgroupFamilyRatio]

private theorem five_power_floor_le (b : ℕ) :
    (5:ℝ)^(b/5) ≤ (2:ℝ)^((7/15:ℝ)*b) := by
  have h : (5:ℝ) ≤ (2:ℝ)^(7/3:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity)
      (by norm_num : (0:ℝ) < 3)).mp
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  apply (pow_le_pow_left₀ (by norm_num) h _).trans
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hdiv : ((b/5:ℕ):ℝ) ≤ (b:ℝ)/5 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 5)).mpr
    exact_mod_cast Nat.div_mul_le_self b 5
  linarith

private theorem five_affine_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+5).descFactorial 5:ℝ)*((D:ℝ)*(5:ℝ)^(b/5)*subgroupCount b) /
          subgroupCountBenchmark (b+5) ≤ K*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio b := by
  obtain ⟨K,hK,hbudget⟩ :=
    strict_width_cold_budget 5 D (7/15) (Nat.cast_nonneg D) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  calc
    _ ≤ ((b+5).descFactorial 5:ℝ)*((D:ℝ)*(2:ℝ)^((7/15:ℝ)*b)*subgroupCount b) /
        subgroupCountBenchmark (b+5) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (five_power_floor_le b) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ K*(2:ℝ)^(-(1/60:ℝ)*b)*totalRatio b := by
      rw [← five_count_ratio_eq_total]
      norm_num at hb ⊢
      simpa only [mul_assoc] using hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem five_comparator_pointing_budget (v E : ℕ) (hv : v ≤ 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop, (b+v)/2+1 ≤ (b+5)/2 →
      ((b+5).descFactorial 5:ℝ)*((E:ℝ)*subgroupCount (b+v)) /
          subgroupCountBenchmark (b+5) ≤ K*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio (b+v) := by
  let d := 5-v
  let C : ℝ := 4*(2:ℝ)^(1/2:ℝ)*(2:ℝ)^(d+2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(E:ℝ)*C*(7:ℝ)^7,by positivity,?_⟩
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 6 7 (c := 1/4)
    (by norm_num)] with b hpoly hk
  have hn : b+v+d = b+5 := by dsimp [d]; omega
  have hdegree : d+2+v = 7 := by dsimp [d]; omega
  have hfactor : ((b+5).descFactorial 5:ℝ) =
      ((b+v).descFactorial v:ℝ)*((b+5).descFactorial d:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+5)
      (show d ≤ 5 by dsimp [d]; omega)).symm
    rw [show b+5-d = b+v by omega, show 5-d=v by dsimp [d]; omega] at h
    exact_mod_cast h
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+6:ℕ):ℝ)^v := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+v) v).trans
      (Nat.pow_le_pow_left (by omega : b+v ≤ b+6) v)
  have hpoint : ((b+5).descFactorial d:ℝ)*subgroupCountBenchmark (b+v) /
      subgroupCountBenchmark (b+5) ≤ C*((b+6:ℕ):ℝ)^(d+2)*(2:ℝ)^(-(1/4:ℝ)*b) := by
    have hraw := benchmark_pointing_le_of_half_difference (b+v) d 1 (by rwa [hn])
    rw [hn] at hraw
    have hexp : (2:ℝ)^(-(1/4:ℝ)*((b+v:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/4:ℝ)*b) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) v]
    have hcast : (((b+5:ℕ):ℝ)+1) = ((b+6:ℕ):ℝ) := by push_cast; ring
    norm_num only [Nat.cast_one, show ((1:ℝ)+1)/4 = 1/2 by norm_num] at hraw
    rw [hcast,mul_pow] at hraw
    apply hraw.trans
    dsimp only [C]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hcoeff : ((b+v).descFactorial v:ℝ)*
      (C*((b+6:ℕ):ℝ)^(d+2)*(2:ℝ)^(-(1/4:ℝ)*b)) ≤
      C*((7:ℝ)^7*(2:ℝ)^(-(1/64:ℝ)*b)) := by
    have hsmall : ((b+6:ℕ):ℝ)^7*(2:ℝ)^(-(1/4:ℝ)*b) ≤
        (7:ℝ)^7*(2:ℝ)^(-(1/8:ℝ)*b) := by
      have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/4:ℝ)*b))
      rw [mul_assoc,← Real.rpow_add (by norm_num),
        show (1/4:ℝ)*b/2+-(1/4:ℝ)*b = -(1/8:ℝ)*b by ring] at h
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using h
    calc
      _ ≤ ((b+6:ℕ):ℝ)^v*(C*((b+6:ℕ):ℝ)^(d+2)*(2:ℝ)^(-(1/4:ℝ)*b)) :=
        mul_le_mul_of_nonneg_right hdesc (by positivity)
      _ = C*(((b+6:ℕ):ℝ)^7*(2:ℝ)^(-(1/4:ℝ)*b)) := by
        rw [← hdegree,pow_add]
        ring
      _ ≤ C*((7:ℝ)^7*(2:ℝ)^(-(1/8:ℝ)*b)) := mul_le_mul_of_nonneg_left hsmall hC
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [Nat.cast_nonneg (α := ℝ) b]
  calc
    _ = ((E:ℝ)*(((b+v).descFactorial v:ℝ)*
        (((b+5).descFactorial d:ℝ)*subgroupCountBenchmark (b+v)/subgroupCountBenchmark (b+5))))*
        totalRatio (b+v) := by
      rw [hfactor, ← five_count_ratio_eq_total]
      field_simp [(subgroupCountBenchmark_pos (b+v)).ne']
    _ ≤ ((E:ℝ)*(((b+v).descFactorial v:ℝ)*
        (C*((b+6:ℕ):ℝ)^(d+2)*(2:ℝ)^(-(1/4:ℝ)*b))))*totalRatio (b+v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpoint (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (familyRatio_nonneg ..)
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _))
      (familyRatio_nonneg ..)).trans_eq (by ring)

private theorem five_additive_count_deletion
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) {v : ℕ} (hv : v ≤ 4) (D E : ℕ)
    (hcount : ∀ b : ℕ, Nat.card {H : Subgroup (Perm (Fin (b+5))) // P (b+5) H} ≤
      (b+5).descFactorial 5 * (D*5^(b/5)*subgroupCount b + E*subgroupCount (b+v))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop, (b+v)/2+1 ≤ (b+5)/2 →
      subgroupFamilyRatio (b+5) (P (b+5)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(totalRatio b+totalRatio (b+v)) := by
  obtain ⟨A,hA,hleft⟩ := five_affine_pointing_budget D
  obtain ⟨B,hB,hright⟩ := five_comparator_pointing_budget v E hv
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb hk
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcount b))
    (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add, add_div]
  apply (add_le_add ha (hb hk)).trans
  rw [mul_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

private theorem five_shifted_forward_rate :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^(-(1/64:ℝ)*((n-5:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
  filter_upwards [eventually_ge_atTop 10,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hnge hdecay
  have hdecay' : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128:ℝ)*n = -((1/128:ℝ)/2)*n by ring] at h
  have hexp : (2:ℝ)^(-(1/64:ℝ)*((n-5:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*((n-5:ℕ):ℝ) by exact_mod_cast (show n ≤ 2*(n-5) by omega)]
  apply hexp.trans
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < n by omega))).mpr
  rw [mul_comm]
  norm_num at hdecay' ⊢
  exact hdecay'

/-- An additive bound on the marked subgroup count gives the forward row
whenever the comparator saves at least one in the half-degree parameter. -/
theorem five_additive_count_forward_row
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) {v : ℕ} (hv : v ≤ 4) (D E : ℕ)
    (hcount : ∀ b : ℕ, Nat.card {H : Subgroup (Perm (Fin (b+5))) // P (b+5) H} ≤
      (b+5).descFactorial 5 * (D*5^(b/5)*subgroupCount b + E*subgroupCount (b+v))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, (n-5+v)/2+1 ≤ n/2 →
      subgroupFamilyRatio n (P n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := five_additive_count_deletion P hv D E hcount
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 5).eventually hrow, eventually_ge_atTop 5,
    five_shifted_forward_rate] with n hn hnge hrate hk
  let b := n-5
  have hnb : b+5 = n := by dsimp [b]; omega
  have hsingle (m : ℕ) (hm : m < n) :
      totalRatio m ≤ ∑ j ∈ Finset.range n, totalRatio j :=
    Finset.single_le_sum (f := totalRatio) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr hm)
  have hsum : totalRatio b+totalRatio (b+v) ≤ 2*∑ m ∈ Finset.range n, totalRatio m :=
    (add_le_add (hsingle b (by omega)) (hsingle (b+v) (by omega))).trans_eq (by ring)
  have hn' := hn (show (b+v)/2+1 ≤ (b+5)/2 by rwa [hnb])
  change subgroupFamilyRatio (b+5) (P (b+5)) ≤ _ at hn'
  rw [hnb] at hn'
  exact hn'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hrate hK) hsum
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)).trans_eq (by ring))

private theorem card_five_additive_quotient_comparison_of_sum (b : ℕ) {v Z : ℕ}
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin v))) (D E : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V))
    (hsum : ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V) ≤ Z) :
    Nat.card {H : Subgroup (Perm (Fin (b+5))) // ∃ u, InducesLocalAction H u U} ≤
      (b+5).descFactorial 5 * (D*5^(b/5)*subgroupCount b + E*Z) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 5 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Finset.mul_sum]
  simp only [Nat.cast_id]
  rw [mul_comm (subgroupCount b) (D*5^(b/5))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left E hsum) _

private theorem card_five_additive_quotient_comparison (b : ℕ) {v : ℕ}
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin v))) (D E : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V)) :
    Nat.card {H : Subgroup (Perm (Fin (b+5))) // ∃ u, InducesLocalAction H u U} ≤
      (b+5).descFactorial 5 * (D*5^(b/5)*subgroupCount b + E*subgroupCount (b+v)) := by
  apply card_five_additive_quotient_comparison_of_sum b U V D E hcomp
  have ht := orbitQuotientMap_tail_le b v 0 0 V
  rw [show b+(0+1)*v = b+v by omega] at ht
  simpa using ht

/-- A comparator on at most three labels gives the width-five forward
row in both ambient parities. -/
theorem five_additive_quotient_comparison_forward_row {v : ℕ}
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin v))) (D E : ℕ) (hv : v ≤ 3)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := five_additive_count_forward_row (fun _ H => ∃ u, InducesLocalAction H u U)
    (hv.trans (by decide)) D E (fun b => card_five_additive_quotient_comparison b U V D E (hcomp b))
  refine ⟨K,hK,?_⟩
  filter_upwards [hrow,eventually_ge_atTop 5] with n hn hsize
  exact hn (by omega)

/-- In even ambient degree, the comparator may retain four labels while
still saving one in the half-degree parameter. -/
theorem five_additive_quotient_comparison_even_forward_row {v : ℕ}
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin v))) (D E : ℕ) (hv : v ≤ 4)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := five_additive_count_forward_row (fun _ H => ∃ u, InducesLocalAction H u U)
    hv D E (fun b => card_five_additive_quotient_comparison b U V D E (hcomp b))
  refine ⟨K,hK,?_⟩
  filter_upwards [hrow,eventually_ge_atTop 5] with n hn hsize
  rintro ⟨m,hm⟩
  exact hn (by omega)

/-- With a four-label comparator, the direct five-point charge has an
exponential forward bound and the retained term keeps its exact marked
predecessor family and parity factor. -/
theorem five_additive_quotient_comparison_marked_predecessor
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin 4))) (D E : ℕ)
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hmark : ∀ n H, (∃ u, InducesLocalAction H u V) → P n H)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * (∑ m ∈ Finset.range n, totalRatio m) +
          (64*(E:ℝ))*((n+1:ℕ):ℝ)^8*(2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ))*
            subgroupFamilyRatio (n-1) (P (n-1)) := by
  obtain ⟨K,hK,hbudget⟩ := five_affine_pointing_budget D
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 5).eventually hbudget, eventually_ge_atTop 5,
    five_shifted_forward_rate] with n hb hn hrate
  let b := n-5
  let m := b+4
  have hnb : b+5 = n := by dsimp [b]; omega
  have hm : m = n-1 := by dsimp [m]; omega
  have hsucc : m+1 = n := by dsimp [m]; omega
  let u : Fin 4 ↪ Fin m := Fin.castLEEmb (by dsimp [m]; omega)
  have hsum : ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V) ≤
      Nat.card {H : Subgroup (Perm (Fin m)) // P m H} := by
    rw [← card_inducesLocalAction u V]
    exact Nat.card_le_card_of_injective
      (fun H : {H // InducesLocalAction H u V} => (⟨H.val,hmark m H.val ⟨u,H.property⟩⟩ :
        {H : Subgroup (Perm (Fin m)) // P m H}))
      (fun _ _ h => Subtype.ext
        (congrArg (fun Z : {H : Subgroup (Perm (Fin m)) // P m H} => Z.val) h))
  have hcount := card_five_additive_quotient_comparison_of_sum b U V D E (hcomp b) hsum
  rw [hnb] at hcount
  have hdirect : ((b+5).descFactorial 5:ℝ)*((D:ℝ)*(5:ℝ)^(b/5)*subgroupCount b) /
        subgroupCountBenchmark (b+5) ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ j ∈ Finset.range n, totalRatio j := by
    apply hb.trans
    rw [mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrate hK)
      (Finset.single_le_sum (f := totalRatio) (fun j _ => familyRatio_nonneg j _)
        (Finset.mem_range.mpr (by omega : b < n)))
      (familyRatio_nonneg ..) (by positivity)
  have hcast : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by
    rw [← hsucc]
    push_cast
    ring
  have hbench : subgroupCountBenchmark m / subgroupCountBenchmark n ≤
      64*((n+1:ℕ):ℝ)^3*(2:ℝ)^(-((m%2:ℕ):ℝ)/4*(m:ℝ)) := by
    simpa only [hsucc,hcast] using benchmark_predecessor_div_le_parity m
  have hdesc : ((b+5).descFactorial 5:ℝ) ≤ ((n+1:ℕ):ℝ)^5 := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+5) 5).trans
      (Nat.pow_le_pow_left (by omega : b+5 ≤ n+1) 5)
  have hcompare : ((b+5).descFactorial 5:ℝ)*
        ((E:ℝ)*Nat.card {H : Subgroup (Perm (Fin m)) // P m H}) /
          subgroupCountBenchmark (b+5) ≤
      (64*(E:ℝ))*((n+1:ℕ):ℝ)^8*(2:ℝ)^(-((m%2:ℕ):ℝ)/4*(m:ℝ))*
        subgroupFamilyRatio m (P m) := by
    rw [hnb]
    calc
      _ = ((E:ℝ)*((n.descFactorial 5:ℝ)*
            (subgroupCountBenchmark m/subgroupCountBenchmark n)))*
            subgroupFamilyRatio m (P m) := by
        rw [subgroupFamilyRatio]
        field_simp [(subgroupCountBenchmark_pos m).ne']
      _ ≤ ((E:ℝ)*(((n+1:ℕ):ℝ)^5*
            (64*((n+1:ℕ):ℝ)^3*(2:ℝ)^(-((m%2:ℕ):ℝ)/4*(m:ℝ)))))*
            subgroupFamilyRatio m (P m) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (hnb ▸ hdesc) hbench
            (div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le)
            (by positivity))
          (Nat.cast_nonneg _)) (familyRatio_nonneg ..)
      _ = _ := by rw [show (8:ℕ)=5+3 by decide,pow_add]; ring
  rw [← hm,subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount)
    (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add,add_div]
  exact add_le_add (hnb ▸ hdirect)
    (by simpa only [hnb,Nat.cast_add,Nat.cast_one] using hcompare)

/-- info: 'Erdos1162.five_additive_quotient_comparison_marked_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_additive_quotient_comparison_marked_predecessor

/-- info: 'Erdos1162.five_additive_quotient_comparison_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_additive_quotient_comparison_forward_row

/-- info: 'Erdos1162.five_additive_quotient_comparison_even_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_additive_quotient_comparison_even_forward_row

end Erdos1162
