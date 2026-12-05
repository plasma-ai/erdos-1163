module

public import Erdos1162.AffineEightComplementTransitivity
public import Erdos1162.EightAffineSolubleBlockDeletion
public import Erdos1162.EightSimpleAffineBlockDeletion
public import Erdos1162.SevenPointLinearComplement
import Mathlib.Tactic.Ring

/-!
# Forward row for affine eight-point blocks

`HasEightAffineBlockAction U` requires a transitive `U` with a minimal block of size eight such that
the permutation group induced on the block by its stabilizer has an abelian minimal normal subgroup.
For each fixed cutoff `W`, the family of subgroups with a marked orbit of this type and width below
`W` has family ratio eventually bounded by a constant times `2^(-n/256)/n` times the sum of
unrestricted ratios in smaller degrees (`bounded_eight_affine_block_forward_row`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

/-- The actual original block has degree eight and a commutative
minimal normal subgroup in its primitive component. -/
def HasEightAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w), letI := ht
    ∃ (B : Set (Fin w)) (_ : IsMinimalBlock U x B), Nat.card B = 8 ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
        ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- The marked orbit occurs below the fixed orbit cutoff. -/
def HasBoundedEightAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasEightAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The two point-stabilizer cases have the same uniform bound for labelled
marked orbits of both ambient parities. -/
private theorem bounded_eight_affine_block_forward_row_of_dichotomy (W : ℕ)
    (classify : ∀ {w : ℕ} (U : Subgroup (Perm (Fin w))), HasEightAffineBlockAction U →
      HasEightSimpleAffineBlockAction U ∨ HasSolubleEightAffineBlockAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedEightAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨A,hA,hfirst⟩ := bounded_eight_simple_affine_block_forward_row W
  obtain ⟨B,hB,hsecond⟩ := bounded_soluble_eight_affine_block_forward_row W ordinary_coarse_count
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hfirst,hsecond] with n hfirst hsecond
  let P : Subgroup (Perm (Fin n)) → Prop := HasBoundedEightAffineBlockAction W
  let S : Subgroup (Perm (Fin n)) → Prop := HasBoundedEightSimpleAffineBlockAction W
  let T : Subgroup (Perm (Fin n)) → Prop := HasBoundedSolubleEightAffineBlockAction W
  have hcover (H : Subgroup (Perm (Fin n))) (h : P H) : S H ∨ T H := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := h
    rcases classify U hU with hs | ht
    · exact Or.inl ⟨w,hw,U,hs,u,hu⟩
    · exact Or.inr ⟨w,hw,U,ht,u,hu⟩
  change subgroupFamilyRatio n P ≤ _
  rw [← familyRatio_split n P S]
  calc
    _ ≤ subgroupFamilyRatio n S + subgroupFamilyRatio n T :=
      add_le_add (familyRatio_mono n (fun _ h => h.2))
        (familyRatio_mono n (fun H h => (hcover H h.1).resolve_left h.2))
    _ ≤ _ := (add_le_add hfirst hsecond).trans_eq (by ring)

/-- The degree-eight affine row uses the original minimal block action. -/
theorem bounded_eight_affine_block_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedEightAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  apply bounded_eight_affine_block_forward_row_of_dichotomy W
  intro w U hU
  obtain ⟨ht,x,B,hB,hsize,N,hN,hne,hcomm,hmin⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let z : B := ⟨x,hB.mem⟩
  have hP := hB.isPreprimitive_inducedGroup
  obtain ⟨hpow,hdim⟩ := affine_eight_translation_dimension hP z N hne hmin hsize
  have htrans := affine_eight_complement_transitive_nonidentity hP z N hne hmin hsize
  rcases affine_eight_complement_dichotomy_of_transitivity hP z N hne hpow hdim htrans with
    ⟨hsimple,hnc⟩ | ⟨P,hPN,hcard,hquot⟩
  · exact Or.inl ⟨ht,x,B,hB,N,hsize,hN,hne,hcomm,hmin,hsimple,hnc⟩
  · exact Or.inr ⟨ht,x,B,hB,N,hsize,hN,hne,hcomm,hmin,P,hPN,hcard,hquot⟩

end Erdos1162

/-- info: 'Erdos1162.bounded_eight_affine_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_eight_affine_block_forward_row
