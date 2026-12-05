module

public import Erdos1162.RelativeBurnside
public import Erdos1162.TransitiveSubgroupCount
public import Erdos1162.BoundedRankSubgroups
public import Erdos1162.SubquadraticExponent
public import Erdos1162.TransitiveGeneration

/-!
# Normal generation from a relative Burnside index

Let `N` be normal in a finite `2`-group, and let `D` be the normal closure of its relative Burnside
defects. If the index of `D` in `N` is at most `2^k`, then
`normalGen_le_of_relativeBurnside_relIndex` gives `normalGenerationNumber N ≤ k`. A certificate for
the index bound can exhibit `m` distinct elements of `D` with `|N| ≤ 2^k m`.
-/

public section

namespace Erdos1162

/-- An index bound for the relative commutator-square subgroup bounds the
number of ambient normal generators. The finite certificate can bound the
index by listing distinct elements of the subgroup. -/
theorem normalGen_le_of_relativeBurnside_relIndex {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] {k : ℕ}
    (hindex : (Subgroup.normalClosure (relativeBurnsideDefects N)).relIndex N ≤ 2^k) :
    normalGenerationNumber N ≤ k := by
  classical
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  let E := D.subgroupOf N
  let Q := N ⧸ E
  let f : N →* Q := QuotientGroup.mk' E
  have hQ : Nat.card Q ≤ 2^k := hindex
  have hr : Group.rank (⊤ : Subgroup Q) ≤ k := by
    rw [Group.rank_congr Subgroup.topEquiv]
    exact (rank_le_natLog_card Q).trans
      ((Nat.log_mono_right hQ).trans_eq (Nat.log_pow (by decide) k))
  obtain ⟨y,hy,-⟩ := exists_closure_range_eq_of_rank_le (H := (⊤ : Subgroup Q)) hr
  choose x hx using fun i => QuotientGroup.mk'_surjective E (y i)
  apply normalGen_le_of_relativeBurnside_tuple hG x
  let S := Set.range (fun i => (x i : G)) ∪ relativeBurnsideDefects N
  let J := Subgroup.normalClosure S
  have hJN : J ≤ N := Subgroup.normalClosure_le_normal
    (Set.union_subset (Set.range_subset_iff.mpr (fun i => (x i).property))
      (relativeBurnsideDefects_subset N))
  have hDJ : D ≤ J := Subgroup.normalClosure_mono Set.subset_union_right
  have hmap : (J.subgroupOf N).map f = ⊤ := by
    apply top_unique
    rw [← hy]
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨i,rfl⟩
    exact ⟨x i,Subgroup.subset_normalClosure (Or.inl ⟨i,rfl⟩),hx i⟩
  have hker : f.ker ≤ J.subgroupOf N := by
    dsimp only [f]
    rw [QuotientGroup.ker_mk']
    exact fun z hz => hDJ hz
  have hJtop : J.subgroupOf N = ⊤ := by
    rw [← Subgroup.comap_map_eq_self hker,hmap,Subgroup.comap_top]
  apply le_antisymm hJN
  intro z hz
  have hmem : (⟨z,hz⟩ : N) ∈ J.subgroupOf N := hJtop.symm ▸ Subgroup.mem_top _
  exact hmem

/-- info: 'Erdos1162.normalGen_le_of_relativeBurnside_relIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_le_of_relativeBurnside_relIndex

end Erdos1162
