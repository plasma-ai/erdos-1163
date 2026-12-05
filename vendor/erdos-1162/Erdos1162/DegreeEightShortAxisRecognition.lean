module

public import Erdos1162.DegreeEightShortAxisData
import Erdos1162.SectionCoverageBooleanData

/-!
# Short axes or residual masks for degree-eight orbits

The local kernel of an induced local action is normal (`InducesLocalAction.localKernel_normal`). The
full short coset rows and the checked short-axis blocks cover all transitive section masks and leave
70 residual source and axis pairs (`shortAxisResidualMasks_length`). Hence a normal axis of a
transitive subgroup of the binary-tree group contains the kernel of a homomorphism to `S₇` or
realizes a residual pair (`degree_eight_short_axis_or_residual`), and likewise for marked binary
eight-point orbits after transport (`marked_eight_short_axis_or_residual`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction

namespace Erdos1162

/-- The exterior-pointwise subgroup of an induced local action is normal
in the actual local group. -/
theorem InducesLocalAction.localKernel_normal {n v : ℕ} {H : Subgroup (Perm (Fin n))}
    {u : Fin v ↪ Fin n} {U : Subgroup (Perm (Fin v))} (hu : InducesLocalAction H u U) :
    (localKernel H u U).Normal := by
  have hv : v ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective u u.injective
  obtain ⟨b,hb⟩ : ∃ b, n = b+v := ⟨n-v,by omega⟩
  subst n
  obtain ⟨x,hx⟩ := (inducedLocalActionEquiv u U).surjective ⟨H,hu⟩
  have he : (inducedLocalActionEquiv u U x).val = H := congrArg Subtype.val hx
  rw [← he, inducedLocalActionEquiv_localKernel]
  apply Subgroup.normal_goursatSnd
  intro l
  have hl : l ∈ x.2.val.map (MonoidHom.snd (Perm (Fin b)) U) := by
    rw [x.2.property.2]
    exact Subgroup.mem_top l
  obtain ⟨g,hg,h⟩ := hl
  exact ⟨⟨g,hg⟩,h⟩

namespace TreeSylowEight

def checkedShortAxisBlocks : List {b : ShortAxisBlock // b.check = true} :=
  shortAxisBlocks0 ++ shortAxisBlocks1 ++ shortAxisBlocks2 ++ shortAxisBlocks3 ++
    shortAxisBlocks4 ++ shortAxisBlocks5 ++ shortAxisBlocks6

/-- The census masks left after the short-axis check. -/
def shortAxisResidualMasks : List (Mask × Mask) :=
  checkedShortAxisBlocks.flatMap (fun b => b.val.remaining.map (Prod.mk b.val.ambient))

/-- There are seventy remaining literal source and axis pairs. -/
theorem shortAxisResidualMasks_length : shortAxisResidualMasks.length = 70 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checkedShortAxisBlocks_cover :
    transitiveSectionMasks.all (fun gm =>
      fullShortCosetRows.any (fun r => r.1 == gm) ||
      checkedShortAxisBlocks.any (fun b => b.val.ambient == gm)) = true := by
  decide +kernel

/-- Every transitive binary-tree subgroup and actual normal axis has a
short coset comparison or a recorded residual mask pair. -/
theorem degree_eight_short_axis_or_residual {G : Subgroup Element} (hG : ReachesAllLeaves G)
    (N : Subgroup G) [N.Normal] :
    (∃ p : G →* Perm (Fin 7), p.ker ≤ N) ∨
      ∃ gm nm, (gm,nm) ∈ shortAxisResidualMasks ∧
        Matches gm G ∧ Matches nm (N.map G.subtype) := by
  obtain ⟨gm,hgm,hGmask⟩ := fast_census_complete G
  obtain ⟨nm,hnm,hNmask⟩ := fast_census_complete (N.map G.subtype)
  have hTrans := fastMasks_transitive_covered gm hgm (transitiveMask_of_reachesAllLeaves hGmask.symm hG)
  have hG' := matches_members hGmask
  have hN := matches_members hNmask
  have hsub : maskLe nm gm = true := by
    apply beq_iff_eq.mpr
    apply and_eq_of_maskRow_subset
    intro x hx
    obtain ⟨g,_,rfl⟩ := (hN x).mp (mem_maskRow.mp hx)
    exact mem_maskRow.mpr ((hG' _).mpr g.property)
  have hCov := List.all_eq_true.mp checkedShortAxisBlocks_cover gm hTrans
  rcases Bool.or_eq_true_iff.mp hCov with hFull | hBlock
  · obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hFull
    have hEq' := beq_iff_eq.mp hEq
    obtain ⟨f,hf⟩ := fullShortCosetRows_sound hr (hEq'.symm ▸ hG')
    exact Or.inl ⟨f,(f.ker_eq_bot_iff.mpr hf).symm ▸ bot_le⟩
  · obtain ⟨b,hb,hEq⟩ := List.any_eq_true.mp hBlock
    have hEq' := beq_iff_eq.mp hEq
    rcases b.val.sound b.property N (hEq'.symm ▸ hG') hN hnm (hEq'.symm ▸ hsub) with h | h
    · exact Or.inl h
    · right
      refine ⟨gm,nm,?_,hG',hN⟩
      apply List.mem_flatMap.mpr
      exact ⟨b,hb,List.mem_map.mpr ⟨nm,h,by rw [hEq']⟩⟩

/-- A literal marked eight-point binary orbit either admits a short
action on its actual axis or realizes a residual pair under transport. -/
theorem marked_eight_short_axis_or_residual {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    [IsPretransitive U (Fin 8)] (hU : IsPGroup 2 U) (hu : InducesLocalAction H u U) :
    HasShortAxisEight H ∨
      ∃ (p : Perm (Fin 8)) (G : Subgroup Element) (e : U ≃* G) (gm nm : Mask),
        (∀ k : U, elementPermutation (e k).val = MulAut.conj p k.val) ∧
        (gm,nm) ∈ shortAxisResidualMasks ∧ Matches gm G ∧
        Matches nm (((localKernel H u U).map e.toMonoidHom).map G.subtype) := by
  obtain ⟨p,G,e,he,hG⟩ := transport_ambient U hU
  let N := localKernel H u U
  let M := N.map e.toMonoidHom
  let : M.Normal := hu.localKernel_normal.map _ e.surjective
  rcases degree_eight_short_axis_or_residual hG M with ⟨f,hf⟩ | ⟨gm,nm,hmasks,hgm,hnm⟩
  · left
    refine ⟨U,u,hu,f.comp e.toMonoidHom,?_⟩
    intro x hx
    have hm : e x ∈ M := hf hx
    exact (Subgroup.mem_map_iff_mem e.injective).mp hm
  · exact Or.inr ⟨p,G,e,gm,nm,he,hmasks,hgm,hnm⟩

end TreeSylowEight
end Erdos1162

/-- info: 'Erdos1162.TreeSylowEight.marked_eight_short_axis_or_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TreeSylowEight.marked_eight_short_axis_or_residual
