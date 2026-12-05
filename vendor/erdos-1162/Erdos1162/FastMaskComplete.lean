module

public import Erdos1162.FastMaskLayer0
public import Erdos1162.FastMaskLayer1
public import Erdos1162.FastMaskLayer2
public import Erdos1162.FastMaskLayer3
public import Erdos1162.FastMaskLayer4
public import Erdos1162.FastMaskLayer5
public import Erdos1162.FastMaskLayer6
public import Erdos1162.FastMaskLayer7

/-!
# Completeness of the fast subgroup mask census

Combines the certificates for all eight mask layers. `fast_census_complete` shows that for every
subgroup of the degree-eight binary-tree group `Element`, some mask in `fastMasks` has exactly that
subgroup as its member set.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

private theorem layer_certificates (s : List Mask) (hs : s ∈ fastMaskLayers) :
    ∃ rs : List FastRow, rs.map FastRow.mask = s ∧ List.Forall (fun r => r.checked ∧
      ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) rs := by
  simp only [fastMaskLayers,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,fastRows0_masks,fastRows0_checks⟩
  · exact ⟨_,fastRows1_masks,fastRows1_checks⟩
  · exact ⟨_,fastRows2_masks,fastRows2_checks⟩
  · exact ⟨_,fastRows3_masks,fastRows3_checks⟩
  · exact ⟨_,fastRows4_masks,fastRows4_checks⟩
  · exact ⟨_,fastRows5_masks,fastRows5_checks⟩
  · exact ⟨_,fastRows6_masks,fastRows6_checks⟩
  · exact ⟨_,fastRows7_masks,fastRows7_checks⟩

/-- The eight literal mask layers contain every subgroup of the binary-tree Sylow group. -/
theorem fast_census_complete (N : Subgroup Element) :
    ∃ m ∈ fastMasks, IndexTwoCensus.members N = maskRow m := by
  refine mask_complete_of_local fastMasks (fastMasks0_subset (by decide +kernel)) ?_ N
  intro m hm ⟨H,hH⟩
  obtain ⟨s,hs,hms⟩ := List.mem_flatten.mp hm
  obtain ⟨rs,hrs,hchecks⟩ := layer_certificates s hs
  rw [← hrs] at hms
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hms
  have hrcheck := List.forall_iff_forall_mem.mp hchecks r hr
  exact r.closesAt hrcheck.1 hH fastMasks hrcheck.2

/-- info: 'Erdos1162.TreeSylowEight.fast_census_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_census_complete

end Erdos1162.TreeSylowEight
