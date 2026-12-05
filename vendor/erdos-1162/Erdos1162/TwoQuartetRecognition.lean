module

public import Erdos1162.TwoQuartetCubicCore
public import Erdos1162.TwoQuartetFullKlein
public import Erdos1162.TwoQuartetGraphDeletion
public import Erdos1162.TwoQuartetIndependentDeletion
public import Erdos1162.TwoQuartetKleinStructure
import Mathlib.Tactic.Ring

/-!
# Case split for two-quartet actions

`HasCommonCubicTwoQuartetLocalAction` requires a transitive two-quartet action with component order
divisible by three, full translation coordinates, a cubic core of order three and equal cubic
coordinate kernels on the two blocks. The corresponding orbit predicate records such a marked
action. The split `two_quartet_local_action_split` places every group satisfying
`HasTwoQuartetLocalAction` in the graph-kernel, minimal Klein or common-cubic case, so
`two_quartet_forward_row_of_common_cubic` reduces the forward row for `HasTwoQuartetOrbit` to the
common-cubic case.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- The remaining two-quartet model has the full Klein layer and the
same cubic kernel on both original quartet blocks. -/
def HasCommonCubicTwoQuartetLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ ht : IsPretransitive U (Fin 8), letI := ht
    ∃ (x : Fin 8) (B : Set (Fin 8)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4),
      Nat.card (blockSystem U B) = 2 ∧ 3 ∣ Nat.card (inducedGroup (stabilizer U B) B) ∧
        Function.Surjective (quartetTranslationCoordinates U hB hsize) ∧
        let ρ := quartetPairingWreath U hB hsize
        let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
        Nat.card (quartetCubicCore ρ f) = 3 ∧
          ∀ i j : blockSystem U B,
            (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker

/-- A physical orbit in the common-cubic two-quartet case. -/
def HasCommonCubicTwoQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, HasCommonCubicTwoQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

/-- On the original two quartet blocks, the block kernel is a graph or the
translation coordinates are full. In the full case, different cubic
kernels force the minimal Klein comparison. -/
theorem two_quartet_local_action_split (U : Subgroup (Perm (Fin 8)))
    (hU : HasTwoQuartetLocalAction U) :
    HasGraphTwoQuartetLocalAction U ∨ HasMinimalKleinTwoQuartetLocalAction U ∨
      HasCommonCubicTwoQuartetLocalAction U := by
  obtain ⟨ht,x,B,hB,hsize,hblocks,hthree⟩ := hU
  let := ht
  by_cases hf : Function.Injective (MulAction.toPermHom (stabilizer U B) B)
  · exact Or.inl ⟨ht,x,B,hB,hsize,hblocks,hthree,hf⟩
  apply Or.inr
  have hfull := twoQuartetTranslationCoordinates_surjective_of_noninjective U hB hsize hblocks hf
  let ρ := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  by_cases hind : ∃ i j : blockSystem U B,
      (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker
  · obtain ⟨hmin,hcent⟩ := two_quartet_independent_klein_kernel_structure U hB hsize hblocks hfull hind
    have hself : Subgroup.centralizer (quartetTranslationKernel U hB hsize : Set U) ≤
        quartetTranslationKernel U hB hsize := by
      intro a ha
      exact hcent a (fun v hv => (Subgroup.mem_centralizer_iff.mp ha v hv).symm)
    exact Or.inl ⟨ht,x,B,hB,hsize,hblocks,hfull,hmin,hself⟩
  · have hsame (i j : blockSystem U B) :
        (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker :=
      not_ne_iff.mp fun h => hind ⟨i,j,h⟩
    exact Or.inr ⟨ht,x,B,hB,hsize,hblocks,hthree,hfull,
      two_quartet_common_cubic_core_card_three U hB hsize hblocks hthree hsame,hsame⟩

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- For both ambient parities, the two-quartet recurrence reduces to the
full translation layer with a shared cubic coordinate kernel. -/
theorem two_quartet_forward_row_of_common_cubic
    (hcommon : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasCommonCubicTwoQuartetOrbit ≤
        C*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨A,hA,ha⟩ := graph_two_quartet_forward_row
  obtain ⟨B,hB,hb⟩ := minimal_klein_two_quartet_forward_row
  obtain ⟨C,hC,hc⟩ := hcommon
  refine ⟨A+B+C,add_nonneg (add_nonneg hA hB) hC,?_⟩
  filter_upwards [ha,hb,hc] with n ha hb hc
  let P := HasGraphTwoQuartetOrbit (n := n)
  let Q := HasMinimalKleinTwoQuartetOrbit (n := n)
  let R := HasCommonCubicTwoQuartetOrbit (n := n)
  have hmark (H : Subgroup (Perm (Fin n))) (h : HasTwoQuartetOrbit H) : (P H ∨ Q H) ∨ R H := by
    obtain ⟨U,hU,u,hu⟩ := h
    rcases two_quartet_local_action_split U hU with h | h | h
    · exact Or.inl (Or.inl ⟨U,h,u,hu⟩)
    · exact Or.inl (Or.inr ⟨U,h,u,hu⟩)
    · exact Or.inr ⟨U,h,u,hu⟩
  have hsplit (S T : Subgroup (Perm (Fin n)) → Prop) :
      subgroupFamilyRatio n (fun H => S H ∨ T H) ≤ subgroupFamilyRatio n S + subgroupFamilyRatio n T := by
    rw [← familyRatio_split n (fun H => S H ∨ T H) S]
    exact add_le_add (familyRatio_mono n (fun _ h => h.2))
      (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
  apply ((familyRatio_mono n hmark).trans (hsplit (fun H => P H ∨ Q H) R)).trans
  apply (add_le_add (hsplit P Q) (le_refl (subgroupFamilyRatio n R))).trans
  exact (add_le_add (add_le_add ha hb) hc).trans_eq (by ring)

/-- info: 'Erdos1162.two_quartet_forward_row_of_common_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_forward_row_of_common_cubic

end Erdos1162
