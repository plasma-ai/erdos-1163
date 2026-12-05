module

public import Erdos1162.BinaryDegreeThirtyTwoStrongProfile
public import Erdos1162.QuotientLogarithmBounds
public import Erdos1162.BinaryRankSixTopRetainedCenter
import Erdos1162.NumberedGroup

/-!
# Unit packet budget for rank-nine actions with a rank-six top

A transitive rank-nine 2-group `U` of degree thirty-two has abelianization of order `512`. For a
rank-six pair top `H` on sixteen blocks, let `d ≤ 4` bound ambient normal generators for every
normal subgroup inside the kernel, and let `Q = U/N` be nonabelian with `N ≤ [U,U]`. If the
surviving kernel has order at most `2^w`, the top quotient `T = H/image(N)` satisfies
`|[T,T]| * |Z(T)| ≤ 2^t`, and `d+w+t ≤ 19`, then `Q` has the unit Normal-F packet
(`rank_nine_rank_six_top_normalF_of_actual_card_budgets`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

/-- The abelianization of a transitive binary permutation group of degree thirty-two
and rank nine has order 512. -/
theorem card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo
    {X : Type*} [Finite X] (U : Subgroup (Perm X)) [IsPretransitive U X]
    (hU : IsPGroup 2 U) (hX : Nat.card X = 32) (hrank : Group.rank U = 9) :
    Nat.card (Abelianization U) = 512 := by
  let e := Finite.equivFinOfCardEq hX
  let φ := numberedGroupEquiv U e
  let V := numberedGroup U e
  let : IsPretransitive V (Fin 32) := isPretransitive_numberedGroup_iff.mpr inferInstance
  have hV := hU.of_equiv φ
  have hVrank : Group.rank V = 9 := (Group.rank_congr φ).symm.trans hrank
  have hexp := abelianization_sq_eq_one_of_normalGenerationGap (G := V) hV (fun N hN hproper => by
    let : N.Normal := hN
    by_contra! hnine
    have hten := ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo
      V hV (Nat.card_fin 32) N hproper (hVrank ▸ hnine)
    omega)
  rw [Nat.card_congr φ.abelianizationCongr.toEquiv,card_abelianization_of_sq_eq_one hV hexp,hVrank]
  decide

end Erdos1162.BinaryNormalF

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

/-- The original rank-nine source with a rank-six top has exact abelianization
ratio eight, so original kernel and retained top budgets give its unit packet. -/
theorem rank_nine_rank_six_top_normalF_of_actual_card_budgets
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32)
    (hrank : Group.rank U = 9) (hTop : Group.rank F.blockPerm.range = 6)
    (d w t : ℕ) (hd : d ≤ 4)
    (hbound : ∀ (A : Subgroup U) [A.Normal], A ≤ F.blockKernel → normalGenerationNumber A ≤ d)
    (N : Subgroup U) [N.Normal] (hN : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x)
    (hW : Nat.card (F.blockKernel.map (QuotientGroup.mk' N)) ≤ 2^w)
    (hjoint : ∀ (M : Subgroup F.blockPerm.range) [M.Normal], M = N.map F.blockPerm.rangeRestrict →
      Nat.card (commutator (F.blockPerm.range ⧸ M))*Nat.card (Subgroup.center (F.blockPerm.range ⧸ M)) ≤ 2^t)
    (hcost : d+w+t ≤ 3+16) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  let : IsMulCommutative beta.ker := by
    rw [hbker]
    exact ⟨⟨fun a b => F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  let M := N.map beta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let f := binaryRetainedTopMap beta N
  have hf := binaryRetainedTopMap_surjective beta hbeta N
  have hker := binaryRetainedTopMap_ker beta N
  have hM : M ≤ commutator F.blockPerm.range := by
    rw [←map_commutator_of_surjective hbeta]
    exact Subgroup.map_mono hN
  have hUab := card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo U hU hCard hrank
  have hQab := (abelianization_card_eq_of_quotient_le_commutator N hN).trans hUab
  have hTab := degreeSixteen_rank_six_abelianization_card F.blockPerm.range
    (hU.of_surjective beta hbeta) hTop
  have hBab := (abelianization_card_eq_of_quotient_le_commutator M hM).trans hTab
  have hpow (k : beta.ker) : (k : U)^2 = 1 :=
    congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hbker ▸ k.property⟩)
  have hbound' (A : Subgroup U) [A.Normal] (hA : A ≤ beta.ker) : normalGenerationNumber A ≤ d :=
    hbound A (hbker ▸ hA)
  have hCenter := binary_quotient_center_le_256_of_rank_six_top F.blockPerm.range hU beta hbeta
    hpow hUab hTop (fun A _ hA => (hbound' A hA).trans hd) N hN hnonab
  have hCardW : Nat.card f.ker ≤ 2^w := by
    change Nat.card (binaryRetainedTopMap beta N).ker ≤ 2^w
    rw [hker,hbker]
    exact hW
  obtain ⟨V,hV,hC,hZ⟩ := quotientLogBound_of_abelianization_card beta
    (fun g hg => hpow ⟨g,hg⟩) N f hf hker (k := 3) (r := 6) hQab hBab
    (fun A hA hK => @hbound' A hA hK) hCardW (hjoint M rfl) hcost hCenter
  exact ⟨V,hV,by simpa only [one_mul] using hC,hZ⟩

end Erdos1162.CyclicBlockCoordinates
