module

public import Erdos1162.ExceptionalMaskTransport
public import Erdos1162.DegreeEightPacketGeometry
public import Erdos1162.EvenCriticalOrbitCover

/-!
# Critical charts from the exceptional degree-eight mask

Suppose conjugation on eight labels identifies the local action of a marked orbit with a subgroup
matching `exceptionalSectionMask`. For each point in the marked support,
`critical_chart_of_exceptional_mask` gives a marked orbit containing that point whose local action
is one of the four even critical profile actions.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.TreeSylowEight

/-- An original marked orbit in the exceptional census row has the
native critical extraspecial chart on its same physical support. -/
theorem critical_chart_of_exceptional_mask {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8)))
    (u : Fin 8 ↪ Fin n) (hu : InducesLocalAction H u U)
    {G : Subgroup Element} {p : Perm (Fin 8)} (e : U ≃* G)
    (he : ∀ k : U, elementPermutation (e k).val = MulAut.conj p k.val)
    (hg : Matches exceptionalSectionMask G) {x : Fin n} (hx : x ∈ Set.range u) :
    ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin n),
      i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group := by
  have hmask : maskRow exceptionalSectionMask = IndexTwoCensus.members G := by
    ext a
    rw [mem_maskRow,IndexTwoCensus.mem_members]
    exact hg a
  have hp : U.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock :=
    (map_eq_conj_of_transport e he).symm.trans (finBlock_of_exceptional_mask hmask)
  let v : Fin 8 ↪ Fin n := p.symm.toEmbedding.trans u
  have hm : InducesLocalAction H v (U.map (MulAut.conj p).toMonoidHom) := by
    constructor
    · intro g hg
      obtain ⟨l,hl⟩ := hu.1 g hg
      refine ⟨⟨MulAut.conj p l.val,⟨l.val,l.property,rfl⟩⟩,?_⟩
      intro i
      change g (u (p.symm i)) = u (p.symm (p (l.val (p.symm i))))
      rw [p.symm_apply_apply]
      exact hl (p.symm i)
    · rintro ⟨q,hq⟩
      obtain ⟨l,hl,rfl⟩ := Subgroup.mem_map.mp hq
      obtain ⟨g,hg,hg'⟩ := hu.2 ⟨l,hl⟩
      refine ⟨g,hg,?_⟩
      intro i
      change g (u (p.symm i)) = u (p.symm (p (l (p.symm i))))
      rw [p.symm_apply_apply]
      exact hg' (p.symm i)
  obtain ⟨a,rfl⟩ := hx
  refine ⟨3,v,by decide,⟨p a,?_⟩,?_⟩
  · change u (p.symm (p a)) = u a
    rw [p.symm_apply_apply]
  · change InducesLocalAction H v ExtraspecialBlock.finBlock
    exact hp ▸ hm

/-- info: 'Erdos1162.TreeSylowEight.critical_chart_of_exceptional_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_chart_of_exceptional_mask

end Erdos1162.TreeSylowEight
