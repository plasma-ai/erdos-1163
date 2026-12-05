module

public import Erdos1162.BinaryRankSixTopRetainedCenter
public import Erdos1162.BinarySmallOrderStructure
import Mathlib.Tactic

/-!
# Quotient center bound under the index-two containment

For a finite 2-group `G` mapping onto a transitive `H ≤ S_16` of rank six with elementary abelian
kernel `K`, where every normal subgroup of `G` inside `K` has at most four normal generators,
suppose every normal `C` with index-two image, `normalGenerationNumber (C ⊓ K) = 4` and `[K, C]` in
the relative Burnside denominator of `C ⊓ K` contains `K`. Then every nonabelian quotient of `G` has
center of order at most `256` (`binary_quotient_center_le_256_of_rank_six_top_containment`).
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.BinaryNormalF

/-- The small center bound for any denominator. At equality in the binary
kernel price, the literal index-two containment excludes a larger center. -/
theorem binary_quotient_center_le_256_of_rank_six_top_containment {G : Type} [Group G] [Finite G]
    (H : Subgroup (Perm (Fin 16))) [IsPretransitive H (Fin 16)]
    (hG : IsPGroup 2 G) (beta : G →* H) (hbeta : Function.Surjective beta)
    [IsMulCommutative beta.ker] (hpow : ∀ k : beta.ker, (k : G)^2 = 1)
    (hrank : Group.rank H = 6)
    (hbound : ∀ (A : Subgroup G) [A.Normal], A ≤ beta.ker → normalGenerationNumber A ≤ 4)
    (hcontain : ∀ (C : Subgroup G) [C.Normal], (C.map beta).index = 2 →
      normalGenerationNumber (C ⊓ beta.ker) = 4 →
      ⁅beta.ker, C⁆ ≤ relativeBurnsideDenominator (C ⊓ beta.ker) → beta.ker ≤ C)
    (N : Subgroup G) [N.Normal] (hnonab : ¬ IsMulCommutative (G ⧸ N)) :
    Nat.card (Subgroup.center (G ⧸ N)) ≤ 256 := by
  let q := QuotientGroup.mk' N
  let M := N.map beta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let Q := G ⧸ N
  let B := H ⧸ M
  let f : Q →* B := binaryRetainedTopMap beta N
  let Z := Subgroup.center Q
  let I := Z.map f
  let C := Z.comap q
  let J := C.map beta
  have hf : Function.Surjective f := binaryRetainedTopMap_surjective beta hbeta N
  have hker : f.ker = beta.ker.map q := binaryRetainedTopMap_ker beta N
  have hH := hG.of_surjective beta hbeta
  have hCenter := binary_quotient_center_card_le_map_mul_pow hG beta hpow N f hker 4 hbound
  by_cases hB : IsMulCommutative B
  · have hBCard : Nat.card B ≤ 64 := by
      let a := Abelianization.map (QuotientGroup.mk' M)
      have ha : Function.Surjective a := by
        intro b
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator B) b
        obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M x
        exact ⟨Abelianization.of y, Abelianization.map_of _ _⟩
      let : Finite (Abelianization H) := inferInstanceAs (Finite (H ⧸ commutator H))
      have h := Nat.card_le_card_of_surjective a ha
      rw [degreeSixteen_rank_six_abelianization_card H hH hrank] at h
      have hCard := (commutator B).card_mul_index
      change Nat.card (commutator B) * Nat.card (Abelianization B) = Nat.card B at hCard
      rw [(commutator_eq_bot_iff B).mpr hB,Subgroup.card_bot,one_mul] at hCard
      exact hCard ▸ h
    have hNC : N ≤ C := by
      intro g hg
      change q g ∈ Z
      rw [show q g = 1 from (QuotientGroup.eq_one_iff g).mpr hg]
      exact Z.one_mem
    have hM : M ≤ J := Subgroup.map_mono hNC
    have hIMap : I = J.map (QuotientGroup.mk' M) := binaryRetainedTopMap_center_image beta N
    have hIJ : I.index = J.index := by
      rw [hIMap,Subgroup.index_map,QuotientGroup.range_mk',Subgroup.index_top,mul_one,
        QuotientGroup.ker_mk',sup_eq_left.mpr hM]
    have hI : I ≠ ⊤ := by
      intro hfull
      have hJ : J = ⊤ := Subgroup.index_eq_one.mp (hIJ ▸ (Subgroup.index_eq_one.mpr hfull))
      exact hnonab (IsMulCommutative.of_comm (quotient_commutes_of_center_preimage_maps_top beta N hJ))
    have hi := I.one_lt_index_of_ne_top hI
    have hiCard := I.index_mul_card
    by_cases hTwo : I.index = 2
    · by_contra! hLarge
      let A := C ⊓ beta.ker
      let L := q.ker ⊓ beta.ker
      let D := relativeBurnsideDenominator A
      let T := Z ⊓ f.ker
      have hAmap : A.map q = T := map_center_preimage_inf_ker beta N f hker
      have hqC : q.ker ≤ C := (QuotientGroup.ker_mk' N).symm ▸ hNC
      have hMatch : q.ker ⊓ A = L := by
        rw [show A = C ⊓ beta.ker from rfl,←inf_assoc,inf_eq_left.mpr hqC]
      have hL : L ≤ A := inf_le_inf hqC le_rfl
      have hD : D ≤ L := le_inf (relativeBurnsideDenominator_center_inf_ker_le beta hpow N)
        ((relativeBurnsideDenominator_le A).trans inf_le_right)
      have hLA : L.relIndex A = Nat.card T := by
        rw [←hMatch,Subgroup.inf_relIndex_right,Subgroup.relIndex_ker,hAmap]
      have hDA : D.relIndex A = 2^normalGenerationNumber A := relativeBurnside_relIndex_eq_pow_normalGen hG A
      have hDvd : Nat.card T ∣ 2^4 := by
        rw [←hLA]
        refine (Subgroup.relIndex_dvd_of_le_left A hD).trans ?_
        rw [hDA]
        exact Nat.pow_dvd_pow _ (hbound A inf_le_right)
      have hTC : Nat.card T = 16 := by
        have hZ := f.ker.relIndex_mul_card (K := Z)
        rw [Subgroup.relIndex_ker,inf_comm] at hZ
        change Nat.card I * Nat.card T = Nat.card Z at hZ
        rw [hTwo] at hiCard
        have hI32 : Nat.card I ≤ 32 := by omega
        have hT8 : 8 < Nat.card T := by
          by_contra! hSmall
          have hProd := Nat.mul_le_mul hI32 hSmall
          change 256 < Nat.card Z at hLarge
          rw [hZ] at hProd
          omega
        obtain ⟨k,hk,hTk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hDvd
        interval_cases k <;> simp_all
      have hBoth : D = L ∧ normalGenerationNumber A = 4 := by
        have hTower := Subgroup.relIndex_mul_relIndex D L A hD hL
        rw [hDA,hLA,hTC] at hTower
        have hTop : normalGenerationNumber A = 4 := by
          have hBound := hbound A inf_le_right
          have hPrice := Nat.le_of_dvd (show 0 < D.relIndex A from by rw [hDA]; positivity)
            (Subgroup.relIndex_dvd_of_le_left A hD)
          rw [hLA,hTC,hDA] at hPrice
          exact le_antisymm hBound ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hPrice)
        rw [hTop] at hTower
        have hOne : D.relIndex L = 1 := by omega
        exact ⟨le_antisymm hD (Subgroup.relIndex_eq_one.mp hOne),hTop⟩
      have hMixed : ⁅beta.ker,C⁆ ≤ D := by
        rw [hBoth.1]
        refine le_inf (Subgroup.commutator_le.mpr ?_) (Subgroup.commutator_le_left _ _)
        intro k _ c hc
        change q ⁅k,c⁆ = 1
        rw [map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp hc) (q k))
      have hK : beta.ker ≤ C := hcontain C (hIJ.symm ▸ hTwo) hBoth.2 hMixed
      have hC : C.index = 2 := (C.index_map_eq hbeta hK).symm.trans (hIJ.symm.trans hTwo)
      have hZ : C.index = Z.index := Z.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
      have h4 := four_le_index_center_of_not_isMulCommutative hnonab
      rw [←hZ,hC] at h4
      omega
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨r,hr⟩ := (hH.of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)).exists_card_eq
      have hDvd : I.index ∣ 2^r := hr ▸ I.index_dvd_card
      obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hDvd
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all
      have hi4 : 4 ≤ I.index := hk ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      have hI16 : Nat.card I ≤ 16 := by
        have h := Nat.mul_le_mul_right (Nat.card I) hi4
        omega
      exact hCenter.trans (Nat.mul_le_mul_right _ hI16)
  · have hZ := degreeSixteen_rank_six_quotient_center_card_le_sixteen H hH hrank M hB
    have hI : Nat.card I ≤ 16 := (Subgroup.card_le_of_le (Subgroup.map_center_le_center hf)).trans hZ
    exact hCenter.trans (Nat.mul_le_mul_right _ hI)

/-- info: 'Erdos1162.BinaryNormalF.binary_quotient_center_le_256_of_rank_six_top_containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_quotient_center_le_256_of_rank_six_top_containment

end Erdos1162.BinaryNormalF
