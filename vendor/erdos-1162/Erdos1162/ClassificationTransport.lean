module

public import Erdos1162.SectionCoverage

/-!
# Transport of transitive 2-groups of degree eight

`transport_ambient` conjugates a transitive 2-group `K` on eight points into the computational copy
`Element`: it gives a subgroup `G` reaching all leaves (`ReachesAllLeaves G`) and an isomorphism
`K ≃* G` under which `elementPermutation` matches conjugation by a fixed permutation, so normal
subgroups correspond. `elementPermutation_injective` shows that the word action of `Element` on
eight leaves is faithful.
-/

@[expose] public section

open Equiv

namespace Erdos1162.TreeSylowEight

theorem elementPermutation_injective : Function.Injective elementPermutation :=
  action_injective.comp elementEquiv.injective

/-- Conjugate a transitive binary permutation group into the computational copy,
retaining the action and a group equivalence for its normal subgroups. -/
theorem transport_ambient (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] :
    ∃ (p : Perm (Fin 8)) (G : Subgroup Element) (e : K ≃* G),
      (∀ k : K, elementPermutation (e k).val = MulAut.conj p k.val) ∧ ReachesAllLeaves G := by
  obtain ⟨p,hp⟩ := conjugate_into K hK
  let c := ((MulAut.conj p).toMonoidHom.comp K.subtype).codRestrict action.range
    (fun k => hp ⟨k.val,k.property,rfl⟩)
  let r := MonoidHom.ofInjective action_injective
  let lift := elementEquiv.symm.toMonoidHom.comp (r.symm.toMonoidHom.comp c)
  have hLift (k : K) : elementPermutation (lift k) = MulAut.conj p k.val := by
    change action (elementEquiv (elementEquiv.symm (r.symm (c k)))) = MulAut.conj p k.val
    rw [MulEquiv.apply_symm_apply]
    exact congrArg Subtype.val (r.apply_symm_apply (c k))
  have hi : Function.Injective lift := by
    intro k l e
    apply K.subtype_injective
    apply (MulAut.conj p).injective
    exact (hLift k).symm.trans ((congrArg elementPermutation e).trans (hLift l))
  let e := MonoidHom.ofInjective hi
  refine ⟨p,lift.range,e,hLift,?_⟩
  intro x
  obtain ⟨k,hkx⟩ := MulAction.exists_smul_eq K (p⁻¹ 0) (p⁻¹ x)
  refine ⟨lift k,⟨k,rfl⟩,?_⟩
  rw [← elementPermutation_apply,hLift,MulAut.conj_apply]
  change p (k.val (p⁻¹ 0)) = x
  change k.val (p⁻¹ 0) = p⁻¹ x at hkx
  rw [hkx]
  exact p.apply_symm_apply x

/-- info: 'Erdos1162.TreeSylowEight.transport_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transport_ambient

end Erdos1162.TreeSylowEight
