module

public import Erdos1162.TripleBlockLineCapacities
public import Erdos1162.MarkedExteriorColdComparison
public import Erdos1162.MarkedExteriorHotTail
public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.OddZeroDefectPredecessorBudget
import all Erdos1162.CyclicOrbitDeletion
import all Erdos1162.FiveActionDeletion

/-!
# Forward bounds for wide triple-block actions

Assume that for every `δ > 0` the number of subgroups of `S_n` is eventually at most
`2^((1/16 + δ) n²)`. Then a transitive action with a minimal block of three points and at least four
blocks has, for all large `n`, the forward row with rate `2^(-n/256) / n`
(`wide_triple_block_local_forward_row`); the proof uses the coarse bound only at four blocks. A
marked orbit of width at least twelve below an orbit cutoff `W` with a minimal block of three points
lies in `HasBoundedWideTripleBlockAction W` (`hasBoundedWideTripleBlockAction_of_minimal_block`),
which under the same assumption satisfies the even and odd polynomial forward bounds
(`bounded_wide_triple_block_polynomial`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- Every actual action with at least four triple blocks has a forward bound
in both parities. The coarse count is used only at four blocks. -/
theorem wide_triple_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 3) (hv : 4 ≤ Nat.card (blockSystem U B))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  let v := Nat.card (blockSystem U B)
  have hw : w = 3*v := by
    symm
    simpa only [hsize,Nat.card_fin,v] using hB.card_mul_card_blockSystem
  have hg : (w-v)/2=v := by omega
  have hlt : v < w := by omega
  by_cases hv₄ : v = 4
  · obtain ⟨V,D,hV⟩ := triple_block_quotient_maps_le_of_line_capacity U hB hsize hv₄
      triple_block_line_capacities_of_four.1 triple_block_line_capacities_of_four.2
    obtain ⟨K,hK,hrow⟩ := triple_block_joint_character_weight U V (by decide : 1 ≤ 2) (51/200) hV
    let Hot (b : ℕ) (J : Subgroup (Perm (Fin b))) := BinaryCharacterHotExterior (Nat.card U) J
    have h₄ : 4 < w := by omega
    apply local_action_forward_row_of_cold_hot h₄ U Hot
      (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse)
    apply local_action_cold_ratio_eventually h₄.le U V (fun b J => ¬ Hot b J) K
      ((51/200:ℝ)+(8/15:ℝ)) hK (by norm_num)
    · rw [show (w-4)/2=4 by omega]
      norm_num
    · intro b J hCold
      have hc (F : Subgroup (Perm (Fin b))) (hle : F ≤ J) (hi : F.relIndex J ≤ Nat.card U) :
          (Nat.card (F →* Multiplicative (ZMod 2)):ℝ) ≤ (2:ℝ)^((51/200:ℝ)*b) :=
        not_lt.mp fun h => hCold ⟨F,hle,hi,h⟩
      simpa only [Nat.reduceSub,Nat.cast_one,mul_one] using hrow b J hc
  · obtain ⟨t₂,t₃,ht,h₂,h₃,hprice⟩ := triple_block_line_capacities_of_five_le v (by omega)
    obtain ⟨V,D,hV⟩ := triple_block_quotient_maps_le_of_line_capacity U hB hsize rfl h₂ h₃
    obtain ⟨K,hK,hrow⟩ := triple_block_joint_character_weight U V ht (1/2) hV
    apply multiplicative_short_orbit_comparison_forward_row hlt U V K
      ((1/2:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃) hK (by positivity)
    · rw [hg]
      linarith only [hprice]
    · intro b J
      exact hrow b J (fun F _ _ => permutation_binary_character_slope F)

/-- The transitive local action contains an original minimal triple block
with at least four original blocks in its orbit. -/
def WideTripleBlockLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 3 ∧ 4 ≤ Nat.card (blockSystem U B)

/-- A marked orbit of width below the cutoff carries the literal triple-block action. -/
def HasBoundedWideTripleBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : Fin W, ∃ U : Subgroup (Perm (Fin w.val)), WideTripleBlockLocalAction U ∧
    ∃ u, InducesLocalAction H u U

/-- A cutoff and a minimal triple block at width at least twelve put the
literal orbit in the bounded triple-block count. -/
theorem hasBoundedWideTripleBlockAction_of_minimal_block {W n w : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))} [ht : IsPretransitive U (Fin w)]
    {u : Fin w ↪ Fin n} (hu : InducesLocalAction H u U) (hcut : HasOrbitCutoff W H) (hw : 12 ≤ w)
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3) :
    HasBoundedWideTripleBlockAction W H := by
  have hprod := hB.card_mul_card_blockSystem
  rw [hsize,Nat.card_fin] at hprod
  have hblocks : 4 ≤ Nat.card (blockSystem U B) := by omega
  exact ⟨⟨w,induced_transitive_width_lt_cutoff u x hu ht hcut⟩,U,
    ⟨ht,x,B,hB,hsize,hblocks⟩,u,hu⟩

/-- The finite menu of wide triple-block actions has polynomial saving
in each ambient parity. -/
theorem bounded_wide_triple_block_polynomial (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    EvenFamilyPolynomialForwardBound (fun _ => HasBoundedWideTripleBlockAction W) ∧
      OddFamilyPolynomialForwardBound (fun _ => HasBoundedWideTripleBlockAction W) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // WideTripleBlockLocalAction U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have h (t : T) : EvenFamilyPolynomialForwardBound (P t) ∧ OddFamilyPolynomialForwardBound (P t) := by
    obtain ⟨ht,x,B,hB,hsize,hv⟩ := t.2.property
    let := ht
    obtain ⟨K,hK,hrow⟩ := wide_triple_block_local_forward_row t.2.val hB hsize hv hcoarse
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num : 0 < (1/256:ℝ))
        (hrow.mono fun _ hr _ => hr),
      exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ)) (hrow.mono fun _ hr _ => hr)⟩
  have cover (n : ℕ) (H : Subgroup (Perm (Fin n))) (hH : HasBoundedWideTripleBlockAction W H) :
      ∃ t : T, P t n H := by
    obtain ⟨w,U,hU,u,hu⟩ := hH
    exact ⟨⟨w,U,hU⟩,u,hu⟩
  exact ⟨(even_family_polynomial_exists_finite P fun t => (h t).1).mono (fun n _ => cover n),
    (odd_family_polynomial_exists_finite P fun t => (h t).2).mono (fun n _ => cover n)⟩

end Erdos1162

/-- info: 'Erdos1162.wide_triple_block_local_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.wide_triple_block_local_forward_row

/-- info: 'Erdos1162.hasBoundedWideTripleBlockAction_of_minimal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.hasBoundedWideTripleBlockAction_of_minimal_block

/-- info: 'Erdos1162.bounded_wide_triple_block_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_wide_triple_block_polynomial
