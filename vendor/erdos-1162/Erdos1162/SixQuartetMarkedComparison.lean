module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.OrbitDeletion
public import Erdos1162.OrbitFibreMoment
public import Erdos1162.MinimalBlock
public import Erdos1162.RemainderCount

/-!
# Marked comparison for six quartet blocks

Defines `SixQuartetLocalAction`, a transitive action on 24 points with a minimal block of four
points and six blocks, and `HasSixQuartetOrbit`. Given
`|OrbitQuotientMap J U| ≤ D 2^((16/15) b) |OrbitQuotientMap J V|` with `V ≤ S_12` for every
`J ≤ S_b`, `six_quartet_marked_comparison` bounds, for all large `b`, the family ratio of subgroups
inducing `U` in degree `b + 24` by `K 2^(-b/64)` times the subgroup ratio in degree `b + 12`. Given
such a comparison for every six-quartet action, `six_quartet_recurrence_of_comparison` gives the
forward row for `HasSixQuartetOrbit` for all large `n`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

local notation "totalRatio" => fun n : ℕ =>
  subgroupFamilyRatio n (fun _ => True)

/-- The extra placement of the retained labels fits into the gap between
the exterior charge and the twelve-point benchmark saving. -/
private theorem six_quartet_placement_le :
    ∀ᶠ b : ℕ in atTop,
      ((b+24).descFactorial 24:ℝ)*(2:ℝ)^((16/15:ℝ)*b) ≤
        ((b+24).descFactorial 12:ℝ)*(13:ℝ)^12*(2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 12 12
    (c := 4/15) (by norm_num)] with b hpoly
  replace hpoly : ((b+12:ℕ):ℝ)^12*(2:ℝ)^(-(4/15:ℝ)*b) ≤
      ((12+1:ℕ):ℝ)^12*(2:ℝ)^(-((4/15:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(4/15:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (4/15:ℝ)*b/2+-(4/15)*b = -((4/15)/2)*b by ring] at h
  have hdesc : ((b+12).descFactorial 12:ℝ) ≤ ((b+12:ℕ):ℝ)^12 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+12) 12
  have hscale : (2:ℝ)^(-((4/15:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+12).descFactorial 12:ℝ)*(2:ℝ)^(-(4/15:ℝ)*b) ≤ (13:ℝ)^12 := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    rw [show (((12+1:ℕ):ℝ)) = 13 by norm_num] at hpoly
    apply hpoly.trans
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (13:ℝ)^12)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+24) (show 12 ≤ 24 by decide)
  rw [show b+24-12 = b+12 by omega, show (24:ℕ)-12 = 12 by decide] at hfactor
  have hshift : (2:ℝ)^((4/3:ℝ)*b) ≤ (2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    gcongr
    exact_mod_cast Nat.le_add_right b 12
  have hsplit : (2:ℝ)^((16/15:ℝ)*b) =
      (2:ℝ)^(-(4/15:ℝ)*b)*(2:ℝ)^((4/3:ℝ)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+24).descFactorial 12:ℝ)*
        (((b+12).descFactorial 12:ℝ)*(2:ℝ)^(-(4/15:ℝ)*b))*(2:ℝ)^((4/3:ℝ)*b) := by
      rw [← hfactor, Nat.cast_mul, hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

/-- A literal twelve-point quotient bounds the marked twenty-four-point
row through a predecessor in the same ambient parity. -/
theorem six_quartet_marked_comparison (U : Subgroup (Perm (Fin 24)))
    (V : Subgroup (Perm (Fin 12))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+24) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+12) := by
  classical
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 12 ((D:ℝ)*(13:ℝ)^12) (4/3)
    (by positivity) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [six_quartet_placement_le, (tendsto_add_atTop_nat 12).eventually hbudget]
    with b hplacement hbudget
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+12)))) := by
    have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
        Nat.card (Subgroup (Perm (Fin (b+12)))) := by
      simpa using orbitQuotientMap_tail_le b 12 0 0 V
    exact_mod_cast h
  have htotal : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U):ℝ)) ≤
      (D:ℝ)*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (Subgroup (Perm (Fin (b+12)))) := by
    calc
      _ ≤ ∑ J : Subgroup (Perm (Fin b)), (D:ℝ)*(2:ℝ)^((16/15:ℝ)*b)*
          Nat.card (OrbitQuotientMap J V) := Finset.sum_le_sum (fun J _ => hcomp b J)
      _ = (D:ℝ)*(2:ℝ)^((16/15:ℝ)*b)*∑ J : Subgroup (Perm (Fin b)),
          (Nat.card (OrbitQuotientMap J V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+24))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+24).descFactorial 24:ℝ)*((D:ℝ)*(2:ℝ)^((16/15:ℝ)*b)*
        Nat.card (Subgroup (Perm (Fin (b+12))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+24))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+24).descFactorial 24:ℝ)*∑ J : Subgroup (Perm (Fin b)),
          (Nat.card (OrbitQuotientMap J U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_le_sum b 24 U
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hexp : (2:ℝ)^(-(1/12:ℝ)*((b+12:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) b]
  have hbudget' : ((b+24).descFactorial 12:ℝ)*((D:ℝ)*(13:ℝ)^12*
        (2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)))*Nat.card (Subgroup (Perm (Fin (b+12)))) /
        subgroupCountBenchmark (b+24) ≤
      K*(2:ℝ)^(-(1/12:ℝ)*((b+12:ℕ):ℝ))*ordinaryRatio (b+12) := by
    simpa only [show b+12+12 = b+24 by omega,
      show ((((12/2:ℕ):ℝ)/4-4/3)/2) = 1/12 by norm_num] using hbudget
  have hn : 0 < subgroupCountBenchmark (b+24) := subgroupCountBenchmark_pos _
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark hn.le).trans
  calc
    _ = ((((b+24).descFactorial 24:ℝ)*(2:ℝ)^((16/15:ℝ)*b))*D)*
        Nat.card (Subgroup (Perm (Fin (b+12)))) / subgroupCountBenchmark (b+24) := by congr 1; ac_rfl
    _ ≤ ((((b+24).descFactorial 12:ℝ)*(13:ℝ)^12*(2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)))*D)*
        Nat.card (Subgroup (Perm (Fin (b+12)))) / subgroupCountBenchmark (b+24) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement (by positivity))
          (by positivity)) hn.le
    _ = ((b+24).descFactorial 12:ℝ)*((D:ℝ)*(13:ℝ)^12*
        (2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)))*Nat.card (Subgroup (Perm (Fin (b+12)))) /
        subgroupCountBenchmark (b+24) := by congr 1; ac_rfl
    _ ≤ _ := hbudget'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hK)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

/-- A literal transitive twenty-four-point local action admits a partition into
six minimal blocks of four points. -/
@[expose] def SixQuartetLocalAction (U : Subgroup (Perm (Fin 24))) : Prop :=
  ∃ (h : IsPretransitive U (Fin 24)) (x : Fin 24),
    letI := h
    ∃ B : Set (Fin 24), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 6

/-- The subgroup induces a six-quartet local action on a marked orbit. -/
@[expose] def HasSixQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, SixQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_six_quartet_row (U : Subgroup (Perm (Fin 24)))
    (hcomp : ∃ V : Subgroup (Perm (Fin 12)), ∃ D : ℕ,
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤
          D*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨V,D,hcomp⟩ := hcomp
  obtain ⟨K,hK,hrow⟩ := six_quartet_marked_comparison U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 24).eventually hrow, eventually_ge_atTop 48,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-24
  have hnb : b+24 = n := by dsimp [b]; omega
  have hbn : b+12 < n := by omega
  have hb : n ≤ 2*b := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : totalRatio (b+12) ≤ ∑ m ∈ Finset.range n, totalRatio m :=
    Finset.single_le_sum (f := totalRatio) (fun m _ => familyRatio_nonneg m _)
      (Finset.mem_range.mpr hbn)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+24) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  have hsimp : (Nat.card (Subgroup (Perm (Fin (b+12)))):ℝ)/subgroupCountBenchmark (b+12) =
      totalRatio (b+12) := by simp [subgroupFamilyRatio]
  rw [hsimp] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

/-- All actual six-quartet orbits admit the exponential forward row, with
the twelve-label comparator in the same ambient parity. -/
theorem six_quartet_recurrence_of_comparison
    (hcomp : ∀ U : Subgroup (Perm (Fin 24)), SixQuartetLocalAction U →
      ∃ V : Subgroup (Perm (Fin 12)), ∃ D : ℕ,
        ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
          (Nat.card (OrbitQuotientMap J U):ℝ) ≤
            D*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasSixQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 24)) // SixQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => fixed_six_quartet_row t.val (hcomp t.val t.property)
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasSixQuartetOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

/-- info: 'Erdos1162.six_quartet_recurrence_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_quartet_recurrence_of_comparison

end Erdos1162
