module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.JointCharacterBudget
public import Erdos1162.OrbitDeletion
public import Erdos1162.OrbitFibreMoment
public import Erdos1162.RemainderCount

/-!
# Marked deletion for diagonal nine-point comparisons

Fix `U ≤ S₉`, `V₃ ≤ S₃`, `V₅ ≤ S₅` and `D`. Suppose every `J ≤ S_b` has at most `D(3^⌊b/3⌋·m₃ + m₅)`
quotient maps to `U`, where `m₃` and `m₅` count its quotient maps to `V₃` and `V₅`. For all large
`b`, `nine_diagonal_quotient_comparison_deletion` bounds the family ratio for `U` in degree `b+9` by
`K·2^(-b/64)` times the sum of total ratios in degrees `b+3` and `b+5`, yielding exponential forward
bounds for individual actions and finite families.
-/

public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem diagonal_count_ratio_eq_total (n : ℕ) :
    (subgroupCount n:ℝ) / subgroupCountBenchmark n = totalRatio n := by
  simp [subgroupFamilyRatio]

/-- A fixed set of retained labels adds a polynomial placement cost.
The strict width gap pays for it and the exterior charge together. -/
theorem retained_width_pointing_budget (s w : ℕ) (D η : ℝ) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hgap : η < ((w/2:ℕ):ℝ)/4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+s+w).descFactorial (s+w):ℝ)*(D*(2:ℝ)^(η*b))*subgroupCount (b+s) /
          subgroupCountBenchmark (b+s+w) ≤
        K*(2:ℝ)^(-(((((w/2:ℕ):ℝ)/4-η)/2)/2)*b)*totalRatio (b+s) := by
  let c : ℝ := ((((w/2:ℕ):ℝ)/4-η)/2)
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget w D η hD hgap
  refine ⟨K*((s+1:ℕ):ℝ)^s,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat s).eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow s s hc] with b hb hpoly
  replace hpoly : ((b+s:ℕ):ℝ)^s*(2:ℝ)^(-c*b) ≤ ((s+1:ℕ):ℝ)^s*(2:ℝ)^(-(c/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*b/2+-c*b = -(c/2)*b by ring] at h
  have hfactor : ((b+s+w).descFactorial (s+w):ℝ) =
      ((b+s).descFactorial s:ℝ)*((b+s+w).descFactorial w:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+s+w) (show w ≤ s+w by omega)).symm
    rw [show b+s+w-w = b+s by omega,show s+w-w = s by omega] at h
    exact_mod_cast h
  have hshift : (2:ℝ)^(η*b) ≤ (2:ℝ)^(η*((b+s:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b s) hη
  have hdecay : (2:ℝ)^(-c*((b+s:ℕ):ℝ)) ≤ (2:ℝ)^(-c*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_add_right b s) (neg_nonpos.mpr hc.le)
  have hdesc : ((b+s).descFactorial s:ℝ) ≤ ((b+s:ℕ):ℝ)^s := by
    exact_mod_cast Nat.descFactorial_le_pow (b+s) s
  have hb' : ((b+s+w).descFactorial w:ℝ)*(D*(2:ℝ)^(η*((b+s:ℕ):ℝ)))*subgroupCount (b+s) /
        subgroupCountBenchmark (b+s+w) ≤ K*(2:ℝ)^(-c*((b+s:ℕ):ℝ))*totalRatio (b+s) := by
    simpa only [c,diagonal_count_ratio_eq_total] using hb
  calc
    _ = ((b+s).descFactorial s:ℝ)*
        (((b+s+w).descFactorial w:ℝ)*(D*(2:ℝ)^(η*b))*subgroupCount (b+s) /
          subgroupCountBenchmark (b+s+w)) := by rw [hfactor]; ring
    _ ≤ ((b+s).descFactorial s:ℝ)*
        (((b+s+w).descFactorial w:ℝ)*(D*(2:ℝ)^(η*((b+s:ℕ):ℝ)))*subgroupCount (b+s) /
          subgroupCountBenchmark (b+s+w)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hshift hD) (by positivity)) (by positivity)
    _ ≤ ((b+s).descFactorial s:ℝ)*(K*(2:ℝ)^(-c*((b+s:ℕ):ℝ))*totalRatio (b+s)) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = K*(((b+s).descFactorial s:ℝ)*(2:ℝ)^(-c*((b+s:ℕ):ℝ)))*totalRatio (b+s) := by ring
    _ ≤ K*(((b+s:ℕ):ℝ)^s*(2:ℝ)^(-c*b))*totalRatio (b+s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hdecay (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hK)
      (familyRatio_nonneg ..)).trans_eq (by dsimp only [c]; ring)

private theorem nine_diagonal_ternary_power_le (b : ℕ) :
    (3:ℝ)^(b/3) ≤ (2:ℝ)^((8/15:ℝ)*b) := by
  have h : (3^(b/3):ℕ)^3 ≤ 3^b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le h

private theorem card_nine_diagonal_quotient_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 9))) (V₃ : Subgroup (Perm (Fin 3)))
    (V₅ : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*(3^(b/3)*Nat.card (OrbitQuotientMap J V₃)+Nat.card (OrbitQuotientMap J V₅))) :
    Nat.card {H : Subgroup (Perm (Fin (b+9))) // ∃ u, InducesLocalAction H u U} ≤
      (b+9).descFactorial 9*(D*(3^(b/3)*subgroupCount (b+3)+subgroupCount (b+5))) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 9 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  exact Nat.mul_le_mul_left D (Nat.add_le_add
    (Nat.mul_le_mul_left _ (by simpa using orbitQuotientMap_tail_le b 3 0 0 V₃))
    (by simpa using orbitQuotientMap_tail_le b 5 0 0 V₅))

/-- The charged three-label term and the uncharged five-label term compare
the marked nine-point action with their exact predecessor counts. -/
theorem nine_diagonal_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 9))) (V₃ : Subgroup (Perm (Fin 3)))
    (V₅ : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*(3^(b/3)*Nat.card (OrbitQuotientMap J V₃)+Nat.card (OrbitQuotientMap J V₅))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(totalRatio (b+3)+totalRatio (b+5)) := by
  obtain ⟨A,hA,hcharged⟩ := retained_width_pointing_budget 3 6 D (8/15)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨B,hB,huncharged⟩ := retained_width_pointing_budget 5 4 D 0
    (by positivity) (by norm_num) (by norm_num)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hcharged,huncharged] with b ha hb
  have hexp (r : ℝ) (hr : 1/64 ≤ r) :
      (2:ℝ)^(-r*b) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)
  have ha' : ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(3:ℝ)^(b/3)*subgroupCount (b+3)) /
      subgroupCountBenchmark (b+9) ≤ A*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio (b+3) := by
    calc
      _ ≤ ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*subgroupCount (b+3)) /
          subgroupCountBenchmark (b+9) := by
        apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (nine_diagonal_ternary_power_le b) (by positivity))
          (by positivity)) (by positivity)
      _ ≤ A*(2:ℝ)^(-(13/240:ℝ)*b)*totalRatio (b+3) := by
        simpa only [show b+3+6 = b+9 by omega,show (3+6:ℕ)=9 by decide,
          show (((((6/2:ℕ):ℝ)/4-8/15)/2)/2) = 13/240 by norm_num,mul_assoc] using ha
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hexp (13/240) (by norm_num)) hA) (familyRatio_nonneg ..)
  have hb' : ((b+9).descFactorial 9:ℝ)*((D:ℝ)*subgroupCount (b+5)) /
      subgroupCountBenchmark (b+9) ≤ B*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio (b+5) := by
    have hb'' : ((b+9).descFactorial 9:ℝ)*((D:ℝ)*subgroupCount (b+5)) /
        subgroupCountBenchmark (b+9) ≤ B*(2:ℝ)^(-(1/8:ℝ)*b)*totalRatio (b+5) := by
      simpa only [show b+5+4 = b+9 by omega,show (5+4:ℕ)=9 by decide,zero_mul,Real.rpow_zero,mul_one,
        show (((((4/2:ℕ):ℝ)/4-0)/2)/2) = 1/8 by norm_num,mul_assoc] using hb
    exact hb''.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hexp (1/8) (by norm_num)) hB) (familyRatio_nonneg ..))
  have hcount := card_nine_diagonal_quotient_comparison b U V₃ V₅ D (hcomp b)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add,mul_add,add_div]
  apply (add_le_add (by simpa only [mul_assoc] using ha') hb').trans
  have hcoef (t : ℝ) (ht : t ≤ A+B) (m : ℕ) :
      t*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio m ≤ (A+B)*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (familyRatio_nonneg ..)
  calc
    _ ≤ (A+B)*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio (b+3)+
        (A+B)*(2:ℝ)^(-(1/64:ℝ)*b)*totalRatio (b+5) := by
      simpa only [mul_assoc] using add_le_add (hcoef A (le_add_of_nonneg_right hB) (b+3))
        (hcoef B (le_add_of_nonneg_left hA) (b+5))
    _ = (A+B)*(2:ℝ)^(-(1/64:ℝ)*b)*(totalRatio (b+3)+totalRatio (b+5)) := by ring

/-- The exact diagonal nine-point comparison gives an exponential forward
row in both parities. -/
theorem nine_diagonal_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 9))) (V₃ : Subgroup (Perm (Fin 3)))
    (V₅ : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*(3^(b/3)*Nat.card (OrbitQuotientMap J V₃)+Nat.card (OrbitQuotientMap J V₅))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := nine_diagonal_quotient_comparison_deletion U V₃ V₅ D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 9).eventually hrow, eventually_ge_atTop 18,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-9
  have hnb : b+9 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : totalRatio (b+3)+totalRatio (b+5) ≤ ∑ m ∈ Finset.range n, totalRatio m := by
    have hsubset : ({b+3,b+5} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := totalRatio)
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b+3 ≠ b+5)] using hp
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

/-- Every finite family of literal nine-point actions satisfying the
diagonal comparison has the same exponential forward rate. -/
theorem nine_diagonal_quotient_comparison_family_forward_row
    (P : Subgroup (Perm (Fin 9)) → Prop)
    (hcomp : ∀ U, P U → ∃ (V₃ : Subgroup (Perm (Fin 3))) (V₅ : Subgroup (Perm (Fin 5))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
        D*(3^(b/3)*Nat.card (OrbitQuotientMap J V₃)+Nat.card (OrbitQuotientMap J V₅))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 9)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V₃ V₅ D hcomp using fun U : T => hcomp U.val U.property
  choose K hK hrow using fun U : T =>
    nine_diagonal_quotient_comparison_forward_row U.val (V₃ U) (V₅ U) (D U) (hcomp U)
  refine ⟨∑ U, K U,Finset.sum_nonneg (fun U _ => hK U),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ U, P U ∧ ∃ u, InducesLocalAction H u U}
  let Rows (U : T) := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : Src) : Σ U : T, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩,H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun H J h =>
    Subtype.ext (congrArg (fun x : Σ U : T, Rows U => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ U, (Nat.card (Rows U):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun U _ => hn U)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

/-- info: 'Erdos1162.nine_diagonal_quotient_comparison_family_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_diagonal_quotient_comparison_family_forward_row

end Erdos1162
