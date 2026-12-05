module

public import Erdos1162.QuartetThreeCharacterCount
public import Erdos1162.JointCharacterBudget
public import Erdos1162.ThreeQuartetMarkedComparison

/-!
# Forward row for three quartet blocks

For a transitive `U ≤ S_w` with a minimal block of four points and three blocks,
`three_quartet_quotient_maps_le` gives
`|OrbitQuotientMap J U| ≤ D 2^((8/15) b) |OrbitQuotientMap J V|` for some `V ≤ S_6` and every
`J ≤ S_b`. Defines `ThreeQuartetLocalAction` on twelve points and `HasThreeQuartetOrbit`, and
`three_quartet_recurrence` bounds, for all large `n`, the family ratio of `HasThreeQuartetOrbit` by
`K 2^(-n/256) / n` times the sum of the total ratios below `n`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ =>
  subgroupFamilyRatio n (fun _ => True)

/-- The actual two layer charges share the mixed exterior signature budget. -/
theorem three_quartet_quotient_maps_le {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (hs : Nat.card (blockSystem U B) = 3) :
    ∃ V : Subgroup (Perm (Fin 6)), ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V) := by
  obtain ⟨V,D,h⟩ := three_quartet_character_count U hB hsize hs
  let d := Nat.card U
  let C := 2^d*3^d
  refine ⟨V,D*C,fun b J => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hc,h₂,h₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  have hweight : M₂*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul h₂ h₃).trans_eq
    dsimp only [C]
    ring
  have hnat : Nat.card (OrbitQuotientMap J U) ≤
      (D*C)*(A₂*A₃)*Nat.card (OrbitQuotientMap J V) := by
    have hh := h b M₂ M₃ J hc
    rw [mul_assoc D M₂ M₃] at hh
    apply (hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hweight))).trans_eq
    ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D*C:ℕ):ℝ)*((A₂*A₃:ℕ):ℝ)*Nat.card (OrbitQuotientMap J V) := by exact_mod_cast hnat
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint)
      (by positivity)) (by positivity))

/-- A literal transitive twelve-point local action admits a partition into
three minimal blocks of four points. -/
@[expose] def ThreeQuartetLocalAction (U : Subgroup (Perm (Fin 12))) : Prop :=
  ∃ (h : IsPretransitive U (Fin 12)) (x : Fin 12),
    letI := h
    ∃ B : Set (Fin 12), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 3

/-- The subgroup induces a three-quartet local action on a marked orbit. -/
@[expose] def HasThreeQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, ThreeQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_three_quartet_row (U : Subgroup (Perm (Fin 12)))
    (hU : ThreeQuartetLocalAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨h,x,B,hB,hr,hs⟩ := hU
  let := h
  obtain ⟨V,D,hcomp⟩ := three_quartet_quotient_maps_le U hB hr hs
  obtain ⟨K,hK,hrow⟩ := three_quartet_marked_comparison U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 12).eventually hrow, eventually_ge_atTop 24,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-12
  have hnb : b+12 = n := by dsimp [b]; omega
  have hbn : b+6 < n := by omega
  have hb : n ≤ 2*b := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : totalRatio (b+6) ≤ ∑ m ∈ Finset.range n, totalRatio m :=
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
  change subgroupFamilyRatio (b+12) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  have hsimp : (Nat.card (Subgroup (Perm (Fin (b+6)))):ℝ)/subgroupCountBenchmark (b+6) =
      totalRatio (b+6) := by simp [subgroupFamilyRatio]
  rw [hsimp] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

/-- All actual three-quartet orbits admit the exponential forward row, with
the six-label comparator in the same ambient parity. -/
theorem three_quartet_recurrence :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasThreeQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 12)) // ThreeQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => fixed_three_quartet_row t.val t.property
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasThreeQuartetOrbit H}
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

/-- info: 'Erdos1162.three_quartet_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_quartet_recurrence

end Erdos1162
