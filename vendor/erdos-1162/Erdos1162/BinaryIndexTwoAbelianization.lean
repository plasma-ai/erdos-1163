module

public import Erdos1162.RelativeBurnsideIndex
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Abelianization bound for index-two normal subgroups

For a normal subgroup `N` of index two, the commutator subgroup lies in the normal closure of the
relative Burnside defects of `N` (`commutator_le_relativeBurnside_of_index_two`). For a finite
2-group `G`, an index-two normal subgroup satisfies
`2^(normalGenerationNumber N + 1) ≤ |Abelianization G|`
(`two_pow_normalGen_succ_le_card_abelianization_of_index_two`).
-/

public section

open scoped commutatorElement

namespace Erdos1162

/-- At index two, the relative square-commutator subgroup contains the ambient
commutator subgroup. Its quotient has a central subgroup with cyclic quotient. -/
theorem commutator_le_relativeBurnside_of_index_two {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hidx : N.index = 2) :
    commutator G ≤ Subgroup.normalClosure (relativeBurnsideDefects N) := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  let q := QuotientGroup.mk' D
  let f := QuotientGroup.map D N (MonoidHom.id G) (by simpa only [Subgroup.comap_id] using hDN)
  have hfker : f.ker ≤ Subgroup.center (G ⧸ D) := by
    rw [show f.ker = N.map q by simp only [f,q,QuotientGroup.ker_map,Subgroup.comap_id]]
    rintro _ ⟨n,hn,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D x
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hidx
  let : IsMulCommutative (G ⧸ D) := f.isMulCommutative_of_isCyclic_of_ker_le_center hfker
  simpa only [q,QuotientGroup.ker_mk'] using Abelianization.commutator_subset_ker q

/-- The full abelianization of a finite binary group has room for the relative
normal generators of an index-two normal subgroup and one further binary digit. -/
theorem two_pow_normalGen_succ_le_card_abelianization_of_index_two {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] (hidx : N.index = 2) :
    2^(normalGenerationNumber N + 1) ≤ Nat.card (Abelianization G) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  obtain ⟨k,hk⟩ := ((hG.to_subgroup N).to_quotient (D.subgroupOf N)).exists_card_eq
  change D.relIndex N = 2^k at hk
  have hr := normalGen_le_of_relativeBurnside_relIndex hG N (k := k)
    (by change D.relIndex N ≤ 2^k; exact hk.le)
  have hc : commutator G ≤ D := commutator_le_relativeBurnside_of_index_two N hidx
  rw [pow_succ]
  calc
    2^normalGenerationNumber N * 2 ≤ D.relIndex N * N.index := by
      rw [hk,hidx]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    _ = D.index := D.relIndex_mul_index hDN
    _ ≤ Nat.card (Abelianization G) :=
      Nat.le_of_dvd (Nat.card_pos (α := G ⧸ commutator G)) (Subgroup.index_dvd_of_le hc)

/-- info: 'Erdos1162.two_pow_normalGen_succ_le_card_abelianization_of_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_pow_normalGen_succ_le_card_abelianization_of_index_two

end Erdos1162
