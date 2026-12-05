module

public import Erdos1162.ElementaryDegreeSixteenSaturation
public import Erdos1162.ElementaryEightOffsetCarry
public import Erdos1162.ElementaryEightCarryRows
public import Erdos1162.ElementaryEightDirections
public import Erdos1162.BinaryIndexTwoAmbientRank
import Mathlib.Tactic

/-!
# A rank lower bound for groups with an elementary eight-block top

Let a permutation `2`-group on sixteen points preserve eight pairs and act transitively on the pairs
with elementary abelian image. If a proper normal subgroup needs at least five generators under
conjugation by the whole group, then the whole group has generator rank at least six
(`six_le_rank_of_elementary_top_of_proper_rank_five`).
-/

public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightCarry

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

/-- A proper normal subgroup of rank five requires ordinary rank at least six
when the actual eight-block top is elementary abelian. -/
theorem six_le_rank_of_elementary_top_of_proper_rank_five
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) : 6 ≤ Group.rank U := by
  by_contra! hrank
  obtain ⟨hKN,hindex,hKrank,hDen⟩ :=
    F.elementary_top_kernel_le_of_proper_rank_five hU hsq (by omega) N hproper hfive
  let f := F.blockPerm.rangeRestrict
  have hf : Function.Surjective f := F.blockPerm.rangeRestrict_surjective
  have hker : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects K)).Normal
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hsquare (g : U) : g^2 ∈ K := by
    change F.blockPerm (g^2) = 1
    rw [map_pow,hsq]
  have htop (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g,rfl⟩ := hf t
    exact Subtype.ext (hsq g)
  obtain ⟨e,c,hcs,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) htop
  have hci := injective_xor_actor e.injective he
  have hcmul := xor_actor_mul he
  have hcomm (g h : U) : ⁅g,h⁆ ∈ D := by
    rw [show D = relativeBurnsideDenominator N ⊓ K from hDen]
    refine ⟨commutator_le_relativeBurnside_of_index_two N hindex
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)),?_⟩
    change ⁅g,h⁆ ∈ F.blockKernel
    rw [← hker,MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    apply hci
    rw [hcmul,hcmul,BitVec.xor_comm]
  let L := elementaryEightLabelMap e
  let M := F.normalSpace K le_rfl
  let B := M.map L.toLinearMap
  have hB : ElementaryEightModule.Stable B :=
    elementaryEightLabelMap_stable e c hcs he (F.normalSpace_stable K le_rfl)
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = ElementaryEightModule.augmentation B := by
    change (F.normalSpace (relativeBurnsideDenominator K) hDK).map L.toLinearMap = _
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
    exact elementaryEightLabelMap_augmentation e c hcs he M
  have hhead : Nat.card B = 8 * Nat.card (ElementaryEightModule.augmentation B) := by
    have hrel := relativeBurnside_relIndex_eq_pow_normalGen hU K
    change D.relIndex K = 2^normalGenerationNumber F.blockKernel at hrel
    rw [hKrank] at hrel
    have hcard := D.relIndex_mul_card K
    rw [hrel,inf_of_le_left hDK] at hcard
    rw [← hAug, ← Nat.card_congr (L.submoduleMap M).toEquiv,
      ← Nat.card_congr (L.submoduleMap (F.normalSpace D hDK)).toEquiv,
      F.card_normalSpace_eq K le_rfl,F.card_normalSpace_eq D hDK]
    exact hcard.symm
  let P := N.map f
  have hPindex : P.index = 2 := (N.index_map_eq hf (hker.symm ▸ hKN)).trans hindex
  have hPcard : Nat.card P = 4 := by
    have hcard := P.index_mul_card
    rw [hPindex,F.card_top_eq_eight_of_elementary hsq] at hcard
    omega
  obtain ⟨t,p,q,ht,_,_,ha,hb,hc,hab,hac,hbc,habc⟩ :=
    exists_three_xor_directions P hPcard c hci hcs hcmul
  obtain ⟨u,hu⟩ := hf t
  obtain ⟨v,hv⟩ := hf p
  obtain ⟨w,hw⟩ := hf q
  have hs (g : U) : delta (c (f g)) (L (F.displacement g)) ∈ B := by
    rw [← F.bits_square_eq_delta e c he g (hsquare g)]
    exact Submodule.mem_map.mpr ⟨_,⟨⟨g^2,hsquare g⟩,rfl⟩,rfl⟩
  have hm (g h : U) :
      delta (c (f h)) (L (F.displacement g)) + delta (c (f g)) (L (F.displacement h)) ∈
        ElementaryEightModule.augmentation B := by
    rw [← hAug]
    exact F.mixed_delta_mem_of_commutator_mem e c he D hDK g h (hcomm g h)
  have hsu : delta (c (f u)) (L (F.displacement u)) ∈ ElementaryEightModule.augmentation B := by
    exact ElementaryEightModule.square_mem_augmentation_of_head_three_row B
      (ElementaryEightModule.head_three_rows B hB hhead) hhead
      (c (f u)) (c (f v)) (c (f w))
      (by simpa only [hu] using ha) (by simpa only [hv] using hb) (by simpa only [hw] using hc)
      (by simpa only [hu,hv] using hab) (by simpa only [hu,hw] using hac)
      (by simpa only [hv,hw] using hbc) (by simpa only [hu,hv,hw] using habc)
      (L (F.displacement u)) (L (F.displacement v)) (L (F.displacement w))
      (hs u) (hs v) (hs w) (hm u v) (hm u w)
  rw [← hAug,← F.bits_square_eq_delta e c he u (hsquare u)] at hsu
  obtain ⟨x,hx,hxu⟩ := Submodule.mem_map.mp hsu
  have hDu : u^2 ∈ D := by
    obtain ⟨d,hd⟩ := hx
    have hdisplacement : F.displacement d.val = F.displacement (u^2) :=
      hd.trans (L.injective hxu)
    have heq : (⟨d.val,hDK d.property⟩ : F.blockKernel) = ⟨u^2,hsquare u⟩ :=
      F.displacementVector_injective (congrArg Multiplicative.ofAdd hdisplacement)
    have hval : d.val = u^2 := congrArg Subtype.val heq
    exact hval ▸ d.property
  change u^2 ∈ relativeBurnsideDenominator F.blockKernel at hDu
  rw [hDen] at hDu
  have huN : u ∉ N := fun h => ht (hu ▸ N.mem_map_of_mem f h)
  have h := normalGen_succ_le_rank_of_index_two hU N hindex huN hDu.1
  omega

/-- info: 'Erdos1162.CyclicBlockCoordinates.six_le_rank_of_elementary_top_of_proper_rank_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_le_rank_of_elementary_top_of_proper_rank_five

end Erdos1162.CyclicBlockCoordinates
