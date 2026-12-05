module

public import Erdos1162.QuotientLogarithmBounds
import Erdos1162.ClassificationTransport
import Erdos1162.DegreeEightPacketData

/-! The quotient logarithm bound for transitive binary groups of degree eight. -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1162

/-- Every nonabelian quotient of a transitive binary group of degree eight has
the coefficient-one bound with limits four and two. -/
theorem quotientLogBound_of_degree_eight {G : Subgroup (Perm (Fin 8))} (hG : IsPGroup 2 G)
    (htrans : ∀ x y : Fin 8, ∃ g : G, g.val x = y) (N : Subgroup G) [hN : N.Normal]
    (hQ : ¬ IsMulCommutative (G ⧸ N)) :
    HasQuotientLogBound (G ⧸ N) 1 4 2 := by
  let : MulAction.IsPretransitive G (Fin 8) := ⟨htrans⟩
  obtain ⟨_, H, e, _, hH⟩ := TreeSylowEight.transport_ambient G hG
  let M := N.map (e : G →* H)
  let : M.Normal := hN.map _ e.surjective
  let q := QuotientGroup.congr N M e rfl
  have hnonab : ¬ IsMulCommutative (H ⧸ M) := by
    intro h
    apply hQ
    exact ⟨⟨fun x y => q.injective (by
      simpa only [map_mul] using h.is_comm.comm (q x) (q y))⟩⟩
  obtain ⟨hm, hhm, heH⟩ := TreeSylowEight.fast_census_complete H
  obtain ⟨mm, hmm, heM⟩ := TreeSylowEight.fast_census_complete (M.map H.subtype)
  have htransmask := TreeSylowEight.transitiveMask_of_reachesAllLeaves heH.symm hH
  have hcover := TreeSylowEight.fastMasks_transitive_covered hm hhm htransmask
  rw [← TreeSylowEight.degreeEightPacketBlockMasks] at hcover
  obtain ⟨b, _, hb⟩ := List.mem_map.mp hcover
  have hMH : M.map H.subtype ≤ H := Subgroup.map_subtype_le M
  have hh := TreeSylowEight.matches_members heH
  have hn := TreeSylowEight.matches_members heM
  have hle : TreeSylowEight.maskLe mm hm = true := by
    apply beq_iff_eq.mpr
    apply TreeSylowEight.and_eq_of_maskRow_subset
    rw [← heM, ← heH]
    intro x hx
    exact IndexTwoCensus.mem_members.mpr (hMH (IndexTwoCensus.mem_members.mp hx))
  obtain ⟨F, hF, hg, hz⟩ := b.val.sound TreeSylowEight.sylowProperPacket
    TreeSylowEight.sylowProperPacket_checked b.property M (hb.symm ▸ hh) hn hmm
    (hb.symm ▸ hle) hnonab
  exact HasQuotientLogBound.of_mulEquiv q.symm ⟨F, hF, by simpa only [one_mul] using hg, hz⟩

end Erdos1162
