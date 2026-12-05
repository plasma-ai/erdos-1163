module

public import Erdos1162.BinaryHighTopKernelData
public import Erdos1162.BinaryKernelAugmentation
public import Erdos1162.ClassificationTransport
import Mathlib.Tactic

/-!
# Derived profile of the rank-five high tops

Let `U` be a rank-five 2-group with exponent-two abelianization and pair coordinates on eight
blocks. Suppose the top has census mask `m` with `RankFivePair m k` for some kernel row `k`, and the
pair kernel `K` needs two ambient normal generators. The top has order `64`, its derived subgroup
has order `8` and census mask `derivedMask m`, and `|[U, U]| = 2 * |K|` with
`relativeBurnsideDenominator K = K ⊓ [U, U]` (`high_top_derived_profile`).
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162.BinaryHighTop

open TreeSylowEight

private def witnesses (m : Mask) (i : Fin 8) : Element × Element :=
  let p : Fin 128 × Fin 128 :=
    if m = 260215927645423530883757052741940396995 then
      ![(0,0),(6,8),(1,8),(7,9),(7,8),(1,14),(6,9),(1,24)] i
    else ![(0,0),(1,2),(2,40),(3,41),(3,40),(2,41),(1,24),(1,26)] i
  (⟨p.1⟩,⟨p.2⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem derivedMask_check {m : Mask} {k : Fin 15} (h : RankFivePair m k) :
    (maskRow m).card = 64 ∧ (maskRow (derivedMask m)).card = 8 ∧
      (∀ i, maskHas m (witnesses m i).1 ∧ maskHas m (witnesses m i).2) ∧
      (∀ x : Element, maskHas (derivedMask m) x → ∃ i, ⁅(witnesses m i).1,(witnesses m i).2⁆ = x) := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel

private theorem card_members (G : Subgroup Element) :
    (IndexTwoCensus.members G).card = Nat.card G := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (IndexTwoCensus.members G)
    (fun _ => IndexTwoCensus.mem_members)).symm

private theorem derivedMask_subset {G : Subgroup Element} {m : Mask} {k : Fin 15}
    (hm : IndexTwoCensus.members G = maskRow m) (hpair : RankFivePair m k) :
    maskRow (derivedMask m) ⊆ IndexTwoCensus.members ((commutator G).map G.subtype) := by
  intro x hx
  have hd := derivedMask_check hpair
  obtain ⟨i,hi⟩ := hd.2.2.2 x (mem_maskRow.mp hx)
  have hmem (y : Element) (hy : maskHas m y) : y ∈ G :=
    IndexTwoCensus.mem_members.mp (hm.symm ▸ mem_maskRow.mpr hy)
  let a : G := ⟨(witnesses m i).1,hmem _ (hd.2.2.1 i).1⟩
  let b : G := ⟨(witnesses m i).2,hmem _ (hd.2.2.1 i).2⟩
  have hc : ⁅a,b⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  apply IndexTwoCensus.mem_members.mpr
  refine ⟨⁅a,b⁆,hc,?_⟩
  change G.subtype ⁅a,b⁆ = x
  rw [map_commutatorElement]
  exact hi

private theorem relativeDenominator_top_eq_commutator {G : Type} [Group G]
    (habel : ∀ a : Abelianization G, a^2 = 1) :
    relativeBurnsideDenominator (⊤ : Subgroup G) = commutator G := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨u,n⟩,rfl⟩ | ⟨n,rfl⟩)
    · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) n.property
    · rw [← Abelianization.ker_of]
      apply MonoidHom.mem_ker.mpr
      rw [map_pow,habel]
  · rw [commutator_eq_normalClosure]
    apply Subgroup.normalClosure_mono
    rintro _ ⟨u,v,rfl⟩
    exact Or.inl ⟨⟨u,⟨v,Subgroup.mem_top v⟩⟩,rfl⟩

end Erdos1162.BinaryHighTop

namespace Erdos1162.CyclicBlockCoordinates

open Equiv TreeSylowEight BinaryHighTop

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

omit [Finite X] in
private theorem relativeDenominator_ker_le_commutator :
    relativeBurnsideDenominator F.blockKernel ≤ commutator U := by
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨u,k⟩,rfl⟩ | ⟨k,rfl⟩)
  · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top k.val)
  · change k.val^2 ∈ commutator U
    have he : k.val^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one k)
    rw [he]
    exact (commutator U).one_mem

/-- The two high-top rows' rank-five actions have the exact derived orders and
the exact pullback mask for the actual top derived group. -/
theorem high_top_derived_profile
    (hU : IsPGroup 2 U) {G : Subgroup Element} {m : Mask} {k : Fin 15}
    (htop : F.blockPerm.range = G.map elementPermutation)
    (hm : IndexTwoCensus.members G = maskRow m) (hpair : RankFivePair m k)
    (hrank : Group.rank U = 5) (habel : ∀ a : Abelianization U, a^2 = 1)
    (hK : normalGenerationNumber F.blockKernel = 2) :
    Nat.card F.blockPerm.range = 64 ∧ Nat.card (commutator F.blockPerm.range) = 8 ∧
      Nat.card (commutator U) = 2 * Nat.card F.blockKernel ∧
      relativeBurnsideDenominator F.blockKernel = F.blockKernel ⊓ commutator U ∧
      IndexTwoCensus.members (((commutator F.blockPerm.range).map F.blockPerm.range.subtype).comap
        elementPermutation) = maskRow (derivedMask m) := by
  let f := F.blockPerm.rangeRestrict
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let I := K ⊓ commutator U
  let T := commutator F.blockPerm.range
  let CG := (commutator G).map G.subtype
  have hf := F.blockPerm.rangeRestrict_surjective
  have hk : f.ker = K := MonoidHom.ker_rangeRestrict _
  have hd := derivedMask_check hpair
  have htopCard : Nat.card F.blockPerm.range = 64 := by
    let e := Subgroup.equivMapOfInjective G elementPermutation elementPermutation_injective
    rw [htop,← Nat.card_congr e.toEquiv,← card_members G,hm,hd.1]
  have hTopMap : T.map F.blockPerm.range.subtype = CG.map elementPermutation := by
    change (commutator F.blockPerm.range).map F.blockPerm.range.subtype =
      ((commutator G).map G.subtype).map elementPermutation
    rw [Subgroup.map_subtype_commutator,Subgroup.map_subtype_commutator,htop,Subgroup.map_commutator]
  have hTopDerivedCard : Nat.card T = Nat.card CG := by
    let eT := Subgroup.equivMapOfInjective T F.blockPerm.range.subtype Subtype.val_injective
    let eG := Subgroup.equivMapOfInjective CG elementPermutation elementPermutation_injective
    rw [Nat.card_congr eT.toEquiv,Nat.card_congr eG.toEquiv,hTopMap]
  have hTopDerivedLower : 8 ≤ Nat.card T := by
    rw [hTopDerivedCard,← card_members CG,← hd.2.1]
    exact Finset.card_le_card (derivedMask_subset hm hpair)
  let : Group.IsNilpotent U := hU.isNilpotent
  have hUIndex := relativeBurnside_relIndex_eq_pow_normalGen hU (⊤ : Subgroup U)
  rw [Subgroup.relIndex_top_right,relativeDenominator_top_eq_commutator habel,
    normalGenerationNumber_top_eq_rank,hrank] at hUIndex
  have hUCard := Subgroup.card_ker_mul_card_of_surjective hf
  rw [hk,htopCard] at hUCard
  have hDerivedU := (commutator U).index_mul_card
  rw [hUIndex,← hUCard] at hDerivedU
  have hDerivedUCard : Nat.card (commutator U) = 2 * Nat.card K := by omega
  have hDleK : D ≤ K := relativeBurnsideDenominator_le _
  have hDleI : D ≤ I := le_inf hDleK (F.relativeDenominator_ker_le_commutator)
  have hDCard := D.relIndex_mul_card (K := K)
  have hDIndex : D.relIndex K = 4 := by
    change (relativeBurnsideDenominator F.blockKernel).relIndex F.blockKernel = 4
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hK]
    decide +kernel
  rw [hDIndex,inf_eq_left.mpr hDleK] at hDCard
  have hDerivedProd := f.ker.relIndex_mul_card (K := commutator U)
  rw [Subgroup.relIndex_ker,map_commutator_of_surjective hf,hk,hDerivedUCard] at hDerivedProd
  change Nat.card T * Nat.card I = 2 * Nat.card K at hDerivedProd
  have hDpositive : 0 < Nat.card D := Nat.card_pos
  have hTopDerivedUpper : Nat.card T ≤ 8 := by
    apply Nat.le_of_mul_le_mul_right (c := Nat.card D) _ hDpositive
    calc
      Nat.card T * Nat.card D ≤ Nat.card T * Nat.card I :=
        Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hDleI)
      _ = 2 * Nat.card K := hDerivedProd
      _ = 8 * Nat.card D := by omega
  have hTCard : Nat.card T = 8 := le_antisymm hTopDerivedUpper hTopDerivedLower
  rw [hTCard,← hDCard] at hDerivedProd
  have hD : D = I := Subgroup.eq_of_le_of_card_ge hDleI (by omega)
  refine ⟨htopCard,hTCard,hDerivedUCard,hD,?_⟩
  change IndexTwoCensus.members ((T.map F.blockPerm.range.subtype).comap elementPermutation) = _
  rw [hTopMap,Subgroup.comap_map_eq_self_of_injective elementPermutation_injective]
  apply (Finset.eq_of_subset_of_card_le (derivedMask_subset hm hpair) ?_).symm
  rw [card_members CG,← hTopDerivedCard,hTCard,hd.2.1]

/-- info: 'Erdos1162.CyclicBlockCoordinates.high_top_derived_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms high_top_derived_profile

end Erdos1162.CyclicBlockCoordinates
