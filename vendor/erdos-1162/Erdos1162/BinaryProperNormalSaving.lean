module

public import Erdos1162.CommutatorNormalGeneration
public import Erdos1162.DegreeEightOrdinaryRank
public import Erdos1162.RelativeBurnsideIndex
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic

/-!
# Normal generator savings for proper normal subgroups

In a finite 2-group, a proper normal subgroup with an elementary abelian supplement needs at least
one fewer ambient normal generator than the whole group. For pair coordinates of a 2-group on `I`,
if the top acts transitively and contains an element with nontrivial square, the normal generation
number of any normal subgroup is at most `⌊|I|/4⌋` plus that of its top image. A proper normal
subgroup mapping onto the whole top always saves one generator
(`CyclicBlockCoordinates.normalGenerationNumber_add_one_le_top_of_map_eq_top`).
-/

public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

/-- A proper normal subgroup supplemented by an elementary abelian subgroup
needs fewer ambient normal generators than the whole group. -/
theorem normalGen_add_one_le_top_of_binary_elementary_supplement
    {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (E N : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤) [IsMulCommutative E]
    (hexp : ∀ e : E, e^2 = 1) (hproper : N ≠ ⊤) :
    normalGenerationNumber N + 1 ≤ normalGenerationNumber (⊤ : Subgroup G) := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  let Q := G ⧸ D
  let q : G →* Q := QuotientGroup.mk' D
  have hD : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  have hsplit (g : G) : ∃ e ∈ E, ∃ n ∈ N, e*n = g :=
    Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
  have hcomm (g n : G) (hn : n ∈ N) : Commute (q g) (q n) := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    change ((⁅g,n⁆ : G) : Q) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  have hqcomm (x y : Q) : x*y = y*x := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective D x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective D y
    obtain ⟨e,he,n,hn,rfl⟩ := hsplit a
    obtain ⟨e',he',n',hn',rfl⟩ := hsplit b
    change Commute (q (e*n)) (q (e'*n'))
    rw [map_mul,map_mul]
    have hEE : Commute e e' := congrArg Subtype.val (mul_comm' (⟨e,he⟩ : E) ⟨e',he'⟩)
    exact ((hEE.map q).mul_right (hcomm e n' hn')).mul_left
      ((hcomm e' n hn).symm.mul_right (hcomm n n' hn'))
  have hsq (x : Q) : x^2 = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D x
    obtain ⟨e,he,n,hn,rfl⟩ := hsplit g
    have he2 : e^2 = 1 := congrArg Subtype.val (hexp ⟨e,he⟩)
    have hn2 : (q n)^2 = 1 := by
      rw [← map_pow]
      change ((n^2 : G) : Q) = 1
      rw [QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure (Or.inr ⟨⟨n,hn⟩,rfl⟩)
    change (q (e*n))^2 = 1
    rw [map_mul,(hcomm e n hn).mul_pow,← map_pow,he2,map_one,hn2,one_mul]
  let qGroup : Group Q := inferInstance
  let : CommGroup Q := { qGroup with mul_comm := hqcomm }
  have hqcard : Nat.card Q ≤ 2^Group.rank Q :=
    Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' Q hsq)
  have hGcard : D.index ≤ 2^Group.rank G :=
    hqcard.trans (Nat.pow_le_pow_right (by decide) (Group.rank_le_of_surjective q
      (QuotientGroup.mk'_surjective D)))
  have hNidx : 2 ≤ N.index := N.one_lt_index_of_ne_top hproper
  have hidx : 2 ≤ D.index := hNidx.trans
    (Nat.le_of_dvd (Nat.card_pos (α := Q)) (Subgroup.index_dvd_of_le hD))
  have hpos : 0 < Group.rank G := by
    by_contra! hr
    rw [Nat.eq_zero_of_le_zero hr,pow_zero] at hGcard
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hle := Nat.mul_le_mul_left (D.relIndex N) hNidx
  rw [D.relIndex_mul_index hD] at hle
  have hprod := hle.trans hGcard
  rw [hk,pow_succ] at hprod
  have hi : D.relIndex N ≤ 2^k := Nat.le_of_mul_le_mul_right hprod (by decide)
  let : Group.IsNilpotent G := hG.isNilpotent
  rw [normalGenerationNumber_top_eq_rank,hk]
  exact Nat.add_le_add_right (normalGen_le_of_relativeBurnside_relIndex hG N hi) 1

/-- A nontrivial square in the top action gives the quarter-kernel budget plus
the normal generator number of the actual image. -/
theorem CyclicBlockCoordinates.normalGen_le_quarter_add_top_of_nontrivial_square
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card I / 4 + normalGenerationNumber (N.map F.blockPerm.rangeRestrict) := by
  let f := F.blockPerm.rangeRestrict
  have hker : normalGenerationNumber (N ⊓ f.ker) ≤ Nat.card I/4 := by
    rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _]
    exact F.normalGenerationNumber_le_card_div_four (N := N ⊓ F.blockKernel) hU inferInstance hsq
      inf_le_right
  exact normalGenerationNumber_le_add_of_le f F.blockPerm.rangeRestrict_surjective N hker le_rfl

/-- A proper normal subgroup whose image on the blocks is the whole block group
needs fewer ambient normal generators than the whole group. -/
theorem CyclicBlockCoordinates.normalGenerationNumber_add_one_le_top_of_map_eq_top
    {X I : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (hfull : N.map F.blockPerm.rangeRestrict = ⊤) (hproper : N ≠ ⊤) :
    normalGenerationNumber N + 1 ≤ normalGenerationNumber (⊤ : Subgroup U) := by
  have hsup : F.blockKernel ⊔ N = ⊤ := by
    rw [sup_comm,show F.blockKernel = F.blockPerm.rangeRestrict.ker from
      (MonoidHom.ker_rangeRestrict _).symm,← Subgroup.comap_map_eq,hfull,Subgroup.comap_top]
  exact normalGen_add_one_le_top_of_binary_elementary_supplement hU F.blockKernel N hsup
    (fun k => Subtype.ext (F.pow_eq_one_of_mem_blockKernel k.property)) hproper

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGenerationNumber_add_one_le_top_of_map_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CyclicBlockCoordinates.normalGenerationNumber_add_one_le_top_of_map_eq_top

end Erdos1162
