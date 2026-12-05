module

public import Erdos1162.DegreeSixteenNormalSubgroups
public import Erdos1162.BinaryQuotientJointBudget
public import Erdos1162.BinaryRetainedTop
public import Erdos1162.CenterImageIndexTwo
import Erdos1162.DegreeEightOrdinaryRank
import Mathlib.Tactic

/-!
# Retained centers over a rank-six degree-16 top

A transitive 2-group `H ≤ S_16` of rank six has abelianization of order `64`
(`degreeSixteen_rank_six_abelianization_card`), and each nonabelian quotient of `H` has center of
order at most `16` (`degreeSixteen_rank_six_quotient_center_card_le_sixteen`). For a finite 2-group
`G` with `|Abelianization G| = 512` mapping onto such `H` with elementary abelian kernel, where
every normal subgroup of `G` inside the kernel has at most four normal generators, every nonabelian
quotient by a normal `N ≤ [G, G]` has center of order at most `256`
(`binary_quotient_center_le_256_of_rank_six_top`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

/-- A transitive rank-six 2-group on sixteen points has abelianization of order 64. -/
theorem degreeSixteen_rank_six_abelianization_card (H : Subgroup (Perm (Fin 16)))
    [IsPretransitive H (Fin 16)] (hH : IsPGroup 2 H) (hrank : Group.rank H = 6) :
    Nat.card (Abelianization H) = 64 := by
  have hexp := abelianization_sq_eq_one_of_normalGenerationGap hH (by
    intro N hN hproper
    let : N.Normal := hN
    rw [hrank]
    exact (normalGenerationNumber_le_five_of_card_eq_sixteen hH inferInstance (by simp) N hproper).trans_lt
      (by decide))
  rw [card_abelianization_of_sq_eq_one hH hexp,hrank]
  decide

/-- A nonabelian quotient of that transitive top has at most sixteen central elements. -/
theorem degreeSixteen_rank_six_quotient_center_card_le_sixteen (H : Subgroup (Perm (Fin 16)))
    [IsPretransitive H (Fin 16)] (hH : IsPGroup 2 H) (hrank : Group.rank H = 6)
    (N : Subgroup H) [N.Normal] (hnonab : ¬ IsMulCommutative (H ⧸ N)) :
    Nat.card (Subgroup.center (H ⧸ N)) ≤ 16 := by
  let : Group.IsNilpotent H := hH.isNilpotent
  have htop : normalGenerationNumber (⊤ : Subgroup H) = 6 :=
    normalGenerationNumber_top_eq_rank.trans hrank
  have hexcess : HasExcess H 16 2 := by
    refine ⟨⟨⊤, inferInstance, by norm_num [htop]⟩, ?_⟩
    intro M hM
    let : M.Normal := hM
    by_cases hproper : M = ⊤
    · norm_num [hproper, htop]
    · have hgen := normalGenerationNumber_le_five_of_card_eq_sixteen
        hH inferInstance (Nat.card_fin 16) M hproper
      norm_num
      exact_mod_cast hgen.trans (by decide : 5 ≤ 6)
  obtain ⟨W, _, _, hW⟩ :=
    quotientLogBound_of_hasExcess_two_of_degree_sixteen hH inferInstance hexcess N hnonab
  exact (Subgroup.card_le_of_le (Subgroup.center_le_centralizer (W : Set (H ⧸ N)))).trans
    ((centralizerLog_le_iff W 4).mp hW)

/-- A rank-six retained top with a binary flip kernel forces the original
nonabelian quotient center to have at most 256 elements. -/
theorem binary_quotient_center_le_256_of_rank_six_top {G : Type} [Group G] [Finite G]
    (H : Subgroup (Perm (Fin 16))) [IsPretransitive H (Fin 16)]
    (hG : IsPGroup 2 G) (beta : G →* H) (hbeta : Function.Surjective beta)
    [IsMulCommutative beta.ker] (hpow : ∀ k : beta.ker, (k : G)^2 = 1)
    (hAb : Nat.card (Abelianization G) = 512) (hrank : Group.rank H = 6)
    (hbound : ∀ (A : Subgroup G) [A.Normal], A ≤ beta.ker → normalGenerationNumber A ≤ 4)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hnonab : ¬ ∀ x y : G ⧸ N, x*y=y*x) : Nat.card (Subgroup.center (G ⧸ N)) ≤ 256 := by
  let M := N.map beta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let Q := G ⧸ N
  let B := H ⧸ M
  let f : Q →* B := binaryRetainedTopMap beta N
  let Z := Subgroup.center Q
  let I := Z.map f
  have hf := binaryRetainedTopMap_surjective beta hbeta N
  have hker := binaryRetainedTopMap_ker beta N
  have hCenter := binary_quotient_center_card_le_map_mul_pow hG beta hpow N f hker 4 hbound
  have hH := hG.of_surjective beta hbeta
  by_cases hB : IsMulCommutative B
  · have hM : M ≤ commutator H := by
      rw [←map_commutator_of_surjective hbeta]
      exact Subgroup.map_mono hN
    have hbCard : Nat.card (Abelianization B) = 64 :=
      (abelianization_card_eq_of_quotient_le_commutator M hM).trans
        (degreeSixteen_rank_six_abelianization_card H hH hrank)
    have hQCard : Nat.card (Abelianization Q) = 512 :=
      (abelianization_card_eq_of_quotient_le_commutator N hN).trans hAb
    have hDb := (commutator_eq_bot_iff B).mpr hB
    have hDerB : Nat.card (commutator B) = 1 := by rw [hDb,Subgroup.card_bot]
    have hBCard : Nat.card B = 64 := by
      have h := (commutator B).card_mul_index
      change Nat.card (commutator B) * Nat.card (Abelianization B) = Nat.card B at h
      rwa [hDerB,hbCard,one_mul,eq_comm] at h
    have hJ : ((Z.comap (QuotientGroup.mk' N)).map beta) ≠ ⊤ := fun h =>
      hnonab (quotient_commutes_of_center_preimage_maps_top beta N h)
    have hI : I ≠ ⊤ := by
      intro h
      change (Subgroup.center (G ⧸ N)).map (binaryRetainedTopMap beta N) = ⊤ at h
      rw [binaryRetainedTopMap_center_image] at h
      apply hJ
      have hNpre : N ≤ Z.comap (QuotientGroup.mk' N) := by
        intro g hg
        change QuotientGroup.mk' N g ∈ Z
        have he : QuotientGroup.mk' N g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
        rw [he]
        exact Z.one_mem
      have he := congrArg (Subgroup.comap (QuotientGroup.mk' M)) h
      rw [Subgroup.comap_map_eq,Subgroup.comap_top,QuotientGroup.ker_mk'] at he
      exact (sup_eq_left.mpr (Subgroup.map_mono hNpre)).symm.trans he
    have hindex := I.one_lt_index_of_ne_top hI
    have hIcard : I.index * Nat.card I = Nat.card B := I.index_mul_card
    rw [hBCard] at hIcard
    by_cases hTwo : I.index = 2
    · let : IsMulCommutative f.ker := hker.symm ▸ (inferInstance : IsMulCommutative (beta.ker.map (QuotientGroup.mk' N)))
      have hZ := center_inf_ker_card_mul_commutator_eq_of_center_map_index_two f hf hTwo
      have hR := binary_derived_card_mul_pow_of_abelianization f hf 3 6 hQCard hbCard
      rw [hDerB,mul_one] at hR
      have h8 := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := commutator Q)) (hZ.trans hR.symm)
      have hSize := f.ker.relIndex_mul_card (K := Z)
      rw [Subgroup.relIndex_ker,inf_comm,h8] at hSize
      change Nat.card I * 8 = Nat.card Z at hSize
      rw [hTwo] at hIcard
      have hI32 : Nat.card I = 32 := by omega
      rw [hI32] at hSize
      change Nat.card Z ≤ 256
      exact hSize.symm.le
    · have hiDvd : I.index ∣ 2^6 := ⟨Nat.card I,hIcard.symm⟩
      obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hiDvd
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all
      have hIFour : 4 ≤ I.index := hk ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      have hi16 : Nat.card I ≤ 16 := by
        have h := Nat.mul_le_mul_right (Nat.card I) hIFour
        omega
      exact hCenter.trans (Nat.mul_le_mul_right _ hi16)
  · have hZ := degreeSixteen_rank_six_quotient_center_card_le_sixteen H hH hrank M hB
    have hI : Nat.card I ≤ 16 := (Subgroup.card_le_of_le (Subgroup.map_center_le_center hf)).trans hZ
    exact hCenter.trans (Nat.mul_le_mul_right _ hI)

end Erdos1162.BinaryNormalF
