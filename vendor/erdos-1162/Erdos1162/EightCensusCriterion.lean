module

public import Erdos1162.ExceptionalMaskTransport
public import Erdos1162.FastMaskData

/-!
# Census criterion for normal generation in degree eight

Suppose every subgroup of the binary-tree group of degree eight has its mask in `fastMasks`, and
every normal subgroup of a transitive one needs at most three normal generators unless both masks
equal `exceptionalSectionMask`. Then each normal subgroup `N` of a transitive `2`-subgroup `K` of
`S₈` needs at most three normal generators, or `N = K` and `K` is conjugate to
`ExtraspecialBlock.finBlock` (`normalGen_le_three_or_conj_finBlock_of_census`).
-/

@[expose] public section

open Equiv

namespace Erdos1162.TreeSylowEight

/-- The checked subgroup and normal-section tables determine the relative
normal generator bound, with the literal extraspecial action as the exception. -/
theorem normalGen_le_three_or_conj_finBlock_of_census
    (complete : ∀ H : Subgroup Element, ∃ m ∈ fastMasks, IndexTwoCensus.members H = maskRow m)
    (classified : ∀ {G : Subgroup Element} (P : Subgroup G) [P.Normal],
      ReachesAllLeaves G → ∀ {gm nm : Mask},
        maskRow gm = IndexTwoCensus.members G →
        maskRow nm = IndexTwoCensus.members (P.map G.subtype) →
        gm ∈ fastMasks → nm ∈ fastMasks →
        normalGenerationNumber P ≤ 3 ∨ (gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask))
    (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] (N : Subgroup K) [N.Normal] :
    normalGenerationNumber N ≤ 3 ∨ N = ⊤ ∧ ∃ p : Perm (Fin 8),
      K.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock := by
  obtain ⟨p,G,e,he,hG⟩ := transport_ambient K hK
  let P := N.map e.toMonoidHom
  let : P.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  obtain ⟨gm,hgm,hmG⟩ := complete G
  obtain ⟨nm,hnm,hmN⟩ := complete (P.map G.subtype)
  rcases classified P hG hmG.symm hmN.symm hgm hnm with h | ⟨rfl,rfl⟩
  · exact Or.inl ((normalGenerationNumber_map_equiv e N) ▸ h)
  · have ht : P = ⊤ := normal_eq_top_of_same_mask P hmG.symm hmN.symm
    have ht' : N = ⊤ := Subgroup.map_injective e.injective
      (ht.trans (Subgroup.map_top_of_surjective _ e.surjective).symm)
    exact Or.inr ⟨ht',p,(map_eq_conj_of_transport e he).symm.trans
      (finBlock_of_exceptional_mask hmG.symm)⟩

/-- info: 'Erdos1162.TreeSylowEight.normalGen_le_three_or_conj_finBlock_of_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_le_three_or_conj_finBlock_of_census

end Erdos1162.TreeSylowEight
