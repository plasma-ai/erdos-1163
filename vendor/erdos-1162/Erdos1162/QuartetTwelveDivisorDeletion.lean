module

public import Erdos1162.MultiplicativeShortOrbitComparison
public import Erdos1162.QuartetTwelveDivisorComparison

/-!
# Deletion of quartet systems with twelve dividing the block count

`TwelveDivisorQuartetLocalAction U` says that a transitive `U` has a minimal block of size four with
a number of blocks divisible by twelve. For each such action,
`twelve_divisor_quartet_local_forward_row` shows that the family ratio of subgroups inducing it is
eventually at most `K·2^(-n/256)/n` times the sum of the total ratios in smaller degrees, and
summing over the finitely many actions below a cutoff gives the same eventual bound
(`bounded_twelve_divisor_quartet_forward_row`) in both ambient parities.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The marked action is transitive and admits original minimal quartet
blocks whose number is divisible by twelve. -/
def TwelveDivisorQuartetLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧
      12 ∣ Nat.card (blockSystem U B)

/-- The literal local action is below the common orbit cutoff. -/
def HasBoundedTwelveDivisorQuartetOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    TwelveDivisorQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

/-- The literal two-sign-label comparison charges a strictly smaller degree
for every marked action with a multiple of twelve quartet blocks. -/
theorem twelve_divisor_quartet_local_forward_row {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (hU : TwelveDivisorQuartetLocalAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨h,x,B,hB,hsize,hdiv⟩ := hU
  let := h
  let s := Nat.card (blockSystem U B)
  have hs : 12 ≤ s := Nat.le_of_dvd Nat.card_pos hdiv
  have hdegree : 4*s = w := by simpa only [s,Nat.card_fin,hsize] using hB.card_mul_card_blockSystem
  have hgap : (w-2*s)/2 = s := by omega
  have hsR : (12:ℝ) ≤ s := by exact_mod_cast hs
  have hmargin : 1/16 ≤ (((w-2*s)/2:ℕ):ℝ)/4-(8/45:ℝ)*(s:ℝ) := by rw [hgap]; linarith
  obtain ⟨V,D,hV⟩ := quartet_quotient_maps_le_of_twelve_dvd U hB hsize hdiv
  exact multiplicative_short_orbit_comparison_forward_row (show 2*s < w by omega) U V
    (D:ℝ) ((8/45:ℝ)*(s:ℝ)) (Nat.cast_nonneg D) (by positivity) hmargin hV

/-- Sum the exact marked quartet estimate over the finite menu of original
local actions. The estimate applies in both ambient parities. -/
theorem bounded_twelve_divisor_quartet_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedTwelveDivisorQuartetOrbit W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // TwelveDivisorQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => twelve_divisor_quartet_local_forward_row t.2.val t.2.property
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedTwelveDivisorQuartetOrbit W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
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

/-- info: 'Erdos1162.twelve_divisor_quartet_local_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.twelve_divisor_quartet_local_forward_row

/-- info: 'Erdos1162.bounded_twelve_divisor_quartet_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_twelve_divisor_quartet_forward_row
