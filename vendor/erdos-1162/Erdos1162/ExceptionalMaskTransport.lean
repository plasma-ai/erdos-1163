module

public import Erdos1162.ClassificationTransport
public import Erdos1162.ExtraspecialEightCensus

/-!
# Transport of the exceptional mask to the extraspecial block

In the computational copy `Element` of the binary-tree group of degree eight, a subgroup whose
member set is given by `exceptionalSectionMask` acts as the extraspecial group
`ExtraspecialBlock.finBlock` (`finBlock_of_exceptional_mask`). A subgroup `N` of `G` whose image has
the same mask row as `G` is all of `G` (`normal_eq_top_of_same_mask`), and an equivalence `K ≃* G`
realized by conjugation by `p` makes the permutation image of `G` the `p`-conjugate of `K`
(`map_eq_conj_of_transport`).
-/

@[expose] public section

open Equiv

namespace Erdos1162.TreeSylowEight

theorem finBlock_of_exceptional_mask {G : Subgroup Element}
    (h : maskRow exceptionalSectionMask = IndexTwoCensus.members G) :
    G.map elementPermutation = ExtraspecialBlock.finBlock := by
  have hm (g : Element) : g ∈ G ↔
      ExtraspecialBlock.blockWordMask.testBit g.val.val = true := by
    rw [← IndexTwoCensus.mem_members,← h,mem_maskRow]
    have hi := g.val.isLt
    unfold maskHas exceptionalSectionMask ExtraspecialBlock.blockWordMask
    change ((BitVec.ofNat 128 259199474627786946894132321794119434435).getLsbD g.val.val = true) ↔ _
    rw [BitVec.getLsbD_ofNat]
    simp only [hi,decide_true,Bool.true_and]
  ext p
  rw [ExtraspecialBlock.mem_finBlock_iff_exists_masked_word]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g.val,(hm g).mp hg,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w⟩,(hm ⟨w⟩).mpr hw,rfl⟩

theorem normal_eq_top_of_same_mask {G : Subgroup Element} (N : Subgroup G) {m : Mask}
    (hG : maskRow m = IndexTwoCensus.members G)
    (hN : maskRow m = IndexTwoCensus.members (N.map G.subtype)) : N = ⊤ := by
  apply Subgroup.map_injective G.subtype_injective
  rw [← MonoidHom.range_eq_map,G.range_subtype]
  ext g
  rw [← IndexTwoCensus.mem_members,← hN,← IndexTwoCensus.mem_members,← hG]

set_option maxHeartbeats 1000000 in
theorem map_eq_conj_of_transport {K : Subgroup (Perm (Fin 8))} {G : Subgroup Element}
    {p : Perm (Fin 8)} (e : K ≃* G)
    (h : ∀ k : K, elementPermutation (e k).val = MulAut.conj p k.val) :
    G.map elementPermutation = K.map (MulAut.conj p).toMonoidHom := by
  apply le_antisymm
  · intro g hg
    obtain ⟨x,hx,hxg⟩ := Subgroup.mem_map.mp hg
    obtain ⟨k,hk⟩ := e.surjective ⟨x,hx⟩
    have hval : (e k).val = x := congrArg Subtype.val hk
    refine Subgroup.mem_map.mpr ⟨k.val,k.property,?_⟩
    calc
      MulAut.conj p k.val = elementPermutation (e k).val := (h k).symm
      _ = elementPermutation x := congrArg elementPermutation hval
      _ = g := hxg
  · intro g hg
    obtain ⟨k,hk,hkg⟩ := Subgroup.mem_map.mp hg
    exact Subgroup.mem_map.mpr ⟨(e ⟨k,hk⟩).val,(e ⟨k,hk⟩).property,(h ⟨k,hk⟩).trans hkg⟩

/-- info: 'Erdos1162.TreeSylowEight.finBlock_of_exceptional_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finBlock_of_exceptional_mask

end Erdos1162.TreeSylowEight
