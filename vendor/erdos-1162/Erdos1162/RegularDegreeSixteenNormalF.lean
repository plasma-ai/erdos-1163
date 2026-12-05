module

public import Erdos1162.DegreeSixteenQuotient
public import Erdos1162.QuotientCenter
public import Erdos1162.ElementaryDegreeSixteenProfiles
public import Erdos1162.ElementaryEightCenterCapacity
public import Erdos1162.ElementaryEightQuotientCenter
import Mathlib.Tactic

/-!
# Normal subgroup packets of rank-six groups over an elementary top

`exists_normal_subgroup_log_bound_of_card_center_le_eight` shows that a finite group whose derived
subgroup has order at most sixteen and whose center has order at most eight has a normal subgroup
`V` with `commutatorLog V + (5/4)·centralizerLog V ≤ 8` and `centralizerLog V ≤ 4`. For a transitive
sixteen-point `2`-group of rank at least six with pair coordinates over a transitive elementary top
on eight blocks, `regular_rank_six_normalF_packet` finds such a `V` in every nonabelian quotient.
-/

public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

/-- When the derived subgroup has order at most sixteen and the center has order at most eight,
the whole group supplies the quotient bounds with coefficient five quarters. -/
theorem exists_normal_subgroup_log_bound_of_card_center_le_eight {G : Type*} [Group G] [Finite G]
    (hd : Nat.card (commutator G) ≤ 16) (hz : Nat.card (Subgroup.center G) ≤ 8) :
    ∃ V : Subgroup G, V.Normal ∧
      commutatorLog V + (5 / 4 : ℝ) * centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  have hg : commutatorLog (⊤ : Subgroup G) ≤ (4 : ℕ) := by
    rw [commutatorLog_le_iff, ← commutator_def]
    exact hd
  have hc : centralizerLog (⊤ : Subgroup G) ≤ (3 : ℕ) := by
    rw [centralizerLog_le_iff, Subgroup.coe_top, Subgroup.centralizer_univ]
    exact hz
  rw [Nat.cast_ofNat] at hg hc
  exact ⟨⊤, inferInstance, by linarith, hc.trans (by norm_num)⟩

namespace CyclicBlockCoordinates

open ElementaryEightModule

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

omit [Finite X] in
private theorem kernel_denominator_le_commutator :
    relativeBurnsideDenominator F.blockKernel ≤ commutator U := by
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨g,k⟩,rfl⟩ | ⟨k,rfl⟩)
  · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top k.val)
  · change k.val^2 ∈ commutator U
    rw [show k.val^2 = 1 from congrArg Subtype.val (F.bits_square_eq_one k)]
    exact Subgroup.one_mem _

/-- Every nonabelian quotient of a rank-six sixteen-point source with an
elementary transitive pair top has the coefficient-five-quarters packet. -/
theorem regular_rank_six_normalF_packet [IsPretransitive U X]
    [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (hrank : 6 ≤ Group.rank U) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧
      commutatorLog V + (5/4 : ℝ)*centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let : Group.IsNilpotent U := hU.isNilpotent
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hfker : f.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have htop := F.card_top_eq_eight_of_elementary hsq
  have hsum := normalGenerationNumber_le_inf_ker_add_map f hf (⊤ : Subgroup U)
  rw [normalGenerationNumber_top_eq_rank,top_inf_eq,hfker,Subgroup.map_top_of_surjective f hf] at hsum
  have htopGen : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ 3 := by
    apply normalGen_le_of_binary_card_le_pow (hU.of_surjective f hf)
    rw [Subgroup.card_top,htop]
    decide
  have hkGen := F.normalGen_le_three_of_elementary_eight_top regular_three_seeds hsq
    F.blockKernel le_rfl
  have hkRank : normalGenerationNumber F.blockKernel = 3 := by omega
  have hrankEq : Group.rank U = 6 := by omega
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨u,rfl⟩ := hf t
    exact Subtype.ext (hsq u)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  let E := elementaryEightLabelMap e
  let B := (F.normalSpace F.blockKernel le_rfl).map E.toLinearMap
  let A := relativeBurnsideDenominator F.blockKernel
  have hAker : A ≤ F.blockKernel := relativeBurnsideDenominator_le _
  have hcardChart (M : Subgroup U) (hM : M ≤ F.blockKernel) :
      Nat.card ((F.normalSpace M hM).map E.toLinearMap) = Nat.card M := by
    exact (Nat.card_congr (E.submoduleMap (F.normalSpace M hM)).toEquiv).symm.trans
      (F.card_normalSpace_eq M hM)
  have hAug : (F.normalSpace A hAker).map E.toLinearMap = augmentation B := by
    rw [F.normalSpace_relativeDenominator_eq_augmentation F.blockKernel le_rfl]
    exact elementaryEightLabelMap_augmentation e c hc he _
  have hStable : Stable B := elementaryEightLabelMap_stable e c hc he
    (F.normalSpace_stable F.blockKernel le_rfl)
  have hAidx : A.relIndex F.blockKernel = 8 := by
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU F.blockKernel,hkRank]
    decide
  have hkCard := A.relIndex_mul_card (K := F.blockKernel)
  rw [hAidx,inf_eq_left.mpr hAker] at hkCard
  have hhead : Nat.card B = 8 * Nat.card (augmentation B) := by
    rw [hcardChart F.blockKernel le_rfl,← hAug,hcardChart A hAker]
    exact hkCard.symm
  obtain ⟨i,hi,hB⟩ := head_three_rows B hStable hhead
  have hUCard := Subgroup.card_ker_mul_card_range F.blockPerm
  rw [htop,← hcardChart F.blockKernel le_rfl] at hUCard
  change Nat.card B * 8 = Nat.card U at hUCard
  have hdegree : Nat.card X = 16 := by
    rw [← Nat.card_congr F.coordinateEquiv,Nat.card_prod,Nat.card_fin,Nat.card_zmod]
  rcases hi with rfl | rfl
  · have hBcard := card_mask_matches hB
    rw [regular_row27_mask_card] at hBcard
    rw [← hBcard] at hUCard
    have hQ : ¬ IsMulCommutative (U ⧸ N) := by
      intro h
      let : IsMulCommutative (U ⧸ N) := h
      exact hnonab mul_comm'
    exact exists_commutatorLog_add_mul_centralizerLog_le hdegree hU hUCard.ge
      (by omega) N hQ le_rfl
  · have hBcard := card_mask_matches hB
    rw [regular_row45_mask_card] at hBcard
    rw [← hBcard] at hUCard
    have hAcard : Nat.card A = 16 := by
      rw [← hcardChart A hAker,hAug]
      have hSize := hhead
      rw [← hBcard] at hSize
      omega
    let D := relativeBurnsideDenominator (⊤ : Subgroup U)
    have hDidx : D.index = 64 := by
      rw [← Subgroup.relIndex_top_right,relativeBurnside_relIndex_eq_pow_normalGen hU,
        normalGenerationNumber_top_eq_rank,hrankEq]
      decide
    have hDcard : Nat.card D = 16 := by
      have h := D.card_mul_index
      rw [hDidx,← hUCard] at h
      omega
    have hCommD : commutator U ≤ D := by
      rw [commutator_def]
      exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
    have hAC : A = commutator U := Subgroup.eq_of_le_of_card_ge
      (F.kernel_denominator_le_commutator) ((Subgroup.card_le_of_le hCommD).trans_eq
        (hDcard.trans hAcard.symm))
    let L := N ⊓ commutator U
    let : L.Normal := inferInstanceAs (N ⊓ commutator U).Normal
    have hLA : L ≤ A := by rw [hAC]; exact inf_le_right
    have hLker : L ≤ F.blockKernel := hLA.trans hAker
    let C := (F.normalSpace L hLker).map E.toLinearMap
    have hCL : Stable C := elementaryEightLabelMap_stable e c hc he (F.normalSpace_stable L hLker)
    have hCA : C ≤ augmentation B := by
      rw [← hAug]
      exact Submodule.map_mono (F.normalSpace_mono hLker hAker hLA)
    have hProper : C ≠ augmentation B := by
      intro h
      have heq : F.normalSpace L hLker = F.normalSpace A hAker :=
        Submodule.map_injective_of_injective (f := E.toLinearMap) E.injective (h.trans hAug.symm)
      have hAL := F.le_of_normalSpace_le hAker hLker heq.ge
      have hDle : commutator U ≤ N := by rw [← hAC]; exact hAL.trans inf_le_left
      let : IsMulCommutative (U ⧸ N) :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hDle
      exact hnonab mul_comm'
    have hCapacity := regular_row45_center_capacity hB hhead hCL hCA hProper
    have hCenter := F.elementaryEight_quotient_center_card_mul_le e c hc he L hLker
    change Nat.card (Subgroup.center (U ⧸ L)) * Nat.card C ≤
      Nat.card (centerActors B C) * Nat.card (centerFixed B C) at hCenter
    let : Finite Word := Finite.of_injective BitVec.toFin (fun _ _ h =>
      BitVec.eq_of_toNat_eq (congrArg Fin.val h))
    let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
    have hzL : Nat.card (Subgroup.center (U ⧸ L)) ≤ 8 :=
      Nat.le_of_mul_le_mul_right (hCenter.trans hCapacity) Nat.card_pos
    have hz := (card_center_quotient_le_card_center_quotient_inf_commutator N).trans hzL
    have hd : Nat.card (commutator (U ⧸ N)) ≤ 16 := by
      let q := QuotientGroup.mk' N
      rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
      exact (Nat.card_le_card_of_surjective (q.subgroupMap (commutator U))
        (q.subgroupMap_surjective (commutator U))).trans_eq (hAC ▸ hAcard)
    exact exists_normal_subgroup_log_bound_of_card_center_le_eight hd hz

/-- info: 'Erdos1162.CyclicBlockCoordinates.regular_rank_six_normalF_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_rank_six_normalF_packet

end CyclicBlockCoordinates

end Erdos1162
