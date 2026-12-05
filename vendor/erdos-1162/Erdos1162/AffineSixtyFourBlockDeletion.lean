module

public import Erdos1162.BinaryAffineOrder
public import Erdos1162.BinaryFixedWordNormalF32
public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.OriginalBlockWeightedTopComparison
public import Erdos1162.StrictWidthQuotientComparison

/-!
# Forward rows for sixty-four-point affine minimal blocks

`HasSixtyFourAffineBlockAction` describes a transitive action with a minimal block of size 64 whose
local component has an abelian minimal normal subgroup. For a fixed such action,
`sixty_four_affine_block_local_forward_row` eventually bounds the family ratio for inducing it by
`K 2^(-n/256)/n` times the sum of all-subgroup family ratios in smaller degrees. For each width
cutoff, `bounded_sixty_four_affine_block_forward_row` gives the same estimate for the union over
such actions below the cutoff.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

/-- An actual original minimal block of size sixty-four with a
commutative minimal normal subgroup in its primitive component. -/
def HasSixtyFourAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w), letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 64 ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
        ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- A marked orbit below the cutoff has an affine minimal block of size sixty-four. -/
def HasBoundedSixtyFourAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasSixtyFourAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem affineSixtyFour_factor_budget :
    affineWreathOrderBudget (2^21 * 3^4 * 5 * 7^2 * 31) ≤ 15 := by
  repeat rw [affineWreathOrderBudget_mul (by norm_num) (by norm_num)]
  have h5 := affineWreathOrderBudget_prime_pow (by decide : Nat.Prime 5) 1
  have h31 := affineWreathOrderBudget_prime_pow (by decide : Nat.Prime 31) 1
  simp only [pow_one,Nat.cast_one,mul_one] at h5 h31
  rw [affineWreathOrderBudget_prime_pow Nat.prime_two,
    affineWreathOrderBudget_prime_pow Nat.prime_three,h5,
    affineWreathOrderBudget_prime_pow (by decide : Nat.Prime 7),h31]
  norm_num [affinePrimeFactorWeight]

/-- The weighted local binary-affine order of degree sixty-four pays for
all quotient lifts while retaining the original top action. -/
theorem sixty_four_affine_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasSixtyFourAffineBlockAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  obtain ⟨ht,x,B,hB,hsize,N,hN,hne,hcomm,hmin⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let s := Nat.card (blockSystem U B)
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  have hw : 64*s = w := by simpa only [hsize,Nat.card_fin,s] using hB.card_mul_card_blockSystem
  have hw₂ : w/2 = 32*s := by omega
  have hw₂' : ((w/2:ℕ):ℝ) = 32*(s:ℝ) := by exact_mod_cast hw₂
  let x₀ : B := ⟨x,hB.mem⟩
  have hcard := primitive_affine_sixty_four_card_dvd hB.isPreprimitive_inducedGroup x₀ N hne hmin hsize
  have hbudget : affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B)) ≤ 15 :=
    (affineWreathOrderBudget_mono_of_dvd (by norm_num) hcard).trans affineSixtyFour_factor_budget
  obtain ⟨L,C,k,hC,hcount⟩ := original_block_weighted_top_comparison U hB
  let η : ℝ := ((s:ℝ)/2)*15
  have hη : (((s:ℝ)/2)*affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B))) ≤ η :=
    mul_le_mul_of_nonneg_left hbudget (by positivity)
  have hgap : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(s:ℝ)/8 := by
    rw [hw₂']
    dsimp only [η]
    linarith only [show (2:ℝ) ≤ s by exact_mod_cast hs]
  have hcount' (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        C*((b+1:ℕ):ℝ)^k*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L) := by
    apply (hcount b J).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w s k U L C η hC
    (by linarith only [hgap]) (Filter.Eventually.of_forall hcount') ordinary_coarse_count
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by omega) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos b).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith only [hgap]) (Nat.cast_nonneg _)

/-- Sum the original sixty-four-point affine block rows over the finite
menu of literal marked actions below any fixed cutoff. -/
theorem bounded_sixty_four_affine_block_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSixtyFourAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasSixtyFourAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => sixty_four_affine_block_local_forward_row t.2.val t.2.property
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedSixtyFourAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun H J he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162

/-- info: 'Erdos1162.bounded_sixty_four_affine_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_sixty_four_affine_block_forward_row
