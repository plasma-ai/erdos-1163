module

public import Erdos1162.RegularRankSixSourceOrientation
public import Erdos1162.ElementaryEightCenterCapacity

/-!
# Source orientation for rank-six groups of order 128

`exists_source_orientation_of_regular_rank_six_order128` shows that a `2`-group `U` of order `128`
and rank at least six, with pair coordinates over an elementary transitive top on eight blocks, has
a regular label chart in which the flip space of the block kernel is row 27, lifts of the three
standard top directions that generate the top, and one orientation vector moving all their
displacements into the flip space.
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightModule

/-- An order-128 rank-six regular-top frame has the literal row-27 kernel
and admits one simultaneous source orientation for its standard top lifts. -/
theorem exists_source_orientation_of_regular_rank_six_order128
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (horder : Nat.card U = 128) :
    ∃ (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3) (u : Fin 3 → U) (a : Fin 8 → ZMod 2),
      Function.Surjective c ∧ (∀ g x, e (g • x) = c g ^^^ e x) ∧
      (∀ w, maskHas (regularRows 27).mask w ↔
        decode w ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) ∧
      (∀ i, c (F.blockPerm.rangeRestrict (u i)) = regularEightDirection i) ∧
      Subgroup.closure (Set.range fun i => F.blockPerm (u i)) = F.blockPerm.range ∧
      ∀ i, F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a ∈ F.normalSpace F.blockKernel le_rfl := by
  have ht (g : F.blockPerm.range) : g^2 = 1 := by
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    exact Subtype.ext (hsq u)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  obtain ⟨hKrank,_,_⟩ := F.regular_top_rank_six_profile hU hrank hsq
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let L := elementaryEightLabelMap e
  let B := (F.normalSpace K le_rfl).map L.toLinearMap
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = augmentation B := by
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
    exact elementaryEightLabelMap_augmentation e c hc he _
  have hcard (M : Subgroup U) (hM : M ≤ K) : Nat.card ((F.normalSpace M hM).map L.toLinearMap) = Nat.card M :=
    (Nat.card_congr (L.submoduleMap (F.normalSpace M hM)).toEquiv).symm.trans (F.card_normalSpace_eq M hM)
  have hDindex : D.relIndex K = 8 := by
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU K,hKrank]
    decide
  have hhead : Nat.card B = 8 * Nat.card (augmentation B) := by
    rw [hcard K le_rfl,← hAug,hcard D hDK]
    have h := D.relIndex_mul_card (K := K)
    rw [hDindex,inf_eq_left.mpr hDK] at h
    exact h.symm
  have hStable : Stable B := elementaryEightLabelMap_stable e c hc he
    (F.normalSpace_stable K le_rfl)
  obtain ⟨j,hj,hrow⟩ := head_three_rows B hStable hhead
  have hcardB : Nat.card B = 16 := by
    have h := Subgroup.card_ker_mul_card_range F.blockPerm
    rw [F.card_top_eq_eight_of_elementary hsq,horder] at h
    change Nat.card K * 8 = 128 at h
    rw [hcard K le_rfl]
    omega
  have h27 : ∀ w, maskHas (regularRows 27).mask w ↔ decode w ∈ B := by
    rcases hj with rfl | rfl
    · exact hrow
    · have h := card_mask_matches hrow
      rw [regular_row45_mask_card,hcardB] at h
      omega
  obtain ⟨u,a,hu,hgen,ha⟩ := F.exists_source_orientation_of_regular_rank_six_row27
    hU hrank hsq e c hc he h27
  exact ⟨e,c,u,a,hc,he,h27,hu,hgen,ha⟩

/-- info: 'Erdos1162.CyclicBlockCoordinates.exists_source_orientation_of_regular_rank_six_order128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_source_orientation_of_regular_rank_six_order128

end Erdos1162.CyclicBlockCoordinates
