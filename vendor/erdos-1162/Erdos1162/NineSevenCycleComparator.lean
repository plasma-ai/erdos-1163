module

public import Erdos1162.OddComparatorInstances
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.NormNum

/-!
# Strict semisimple covers in degree nine from orders five and seven

`card_quotient_dvd_twelve_of_seven_dvd` shows that a normal subgroup of order divisible by seven in
a faithful group of degree nine has quotient of order dividing `12`. For a nonabelian minimal normal
subgroup `M` of `U ≤ S₉` with `7 ∣ |M|`, `hasStrictSemisimpleCover_nine_of_seven_dvd` gives a strict
cover on seven labels and `hasTwoLabelComparator_nine_of_seven_dvd` gives a comparator saving two
labels. For primitive `U`, `5 ∣ |M|` also gives a strict cover, and
`hasStrictSemisimpleCover_or_card_two_three_of_primitive_nine` yields a strict cover or
`|M| = 2^a·3^b`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- A group of order dividing twelve acts faithfully on seven points: on the cosets
of a Sylow `2`-subgroup (at most three) together with the cosets of a Sylow
`3`-subgroup (at most four). -/
private theorem exists_injective_perm_seven_of_card_dvd_twelve (Q : Type) [Group Q] [Finite Q]
    (hQ : Nat.card Q ∣ 12) : ∃ φ : Q →* Perm (Fin 7), Function.Injective φ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S₂ : Sylow 2 Q := default
  let S₃ : Sylow 3 Q := default
  let A := Q ⧸ (S₂ : Subgroup Q)
  let B := Q ⧸ (S₃ : Subgroup Q)
  -- Both coset actions together are faithful, since the two Sylow subgroups meet trivially.
  let act : Q →* Perm A × Perm B := (MulAction.toPermHom Q A).prod (MulAction.toPermHom Q B)
  have hact : Function.Injective act := by
    refine (injective_iff_map_eq_one act).mpr fun q hq => ?_
    have hA : q ∈ (S₂ : Subgroup Q) := (S₂ : Subgroup Q).normalCore_le
      ((S₂ : Subgroup Q).normalCore_eq_ker ▸ (MonoidHom.mem_ker.mpr (congrArg Prod.fst hq)))
    have hB : q ∈ (S₃ : Subgroup Q) := (S₃ : Subgroup Q).normalCore_le
      ((S₃ : Subgroup Q).normalCore_eq_ker ▸ (MonoidHom.mem_ker.mpr (congrArg Prod.snd hq)))
    obtain ⟨a, ha⟩ := S₂.isPGroup'.exists_card_eq
    obtain ⟨b, hb⟩ := S₃.isPGroup'.exists_card_eq
    have hcop : Nat.Coprime (Nat.card (S₂ : Subgroup Q)) (Nat.card (S₃ : Subgroup Q)) := by
      rw [ha, hb]
      exact Nat.Coprime.pow a b (by norm_num)
    exact Subgroup.disjoint_def.mp (Subgroup.disjoint_of_coprime_natCard hcop) hA hB
  -- Each index is a divisor of twelve avoiding the relevant prime.
  have hA3 : Nat.card A ≤ 3 := by
    have hdvd : (S₂ : Subgroup Q).index ∣ 12 := (Subgroup.index_dvd_card _).trans hQ
    have hodd := S₂.not_dvd_index
    change (S₂ : Subgroup Q).index ≤ 3
    generalize (S₂ : Subgroup Q).index = d at hdvd hodd ⊢
    have hd : d ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases d <;> omega
  have hB4 : Nat.card B ≤ 4 := by
    have hdvd : (S₃ : Subgroup Q).index ∣ 12 := (Subgroup.index_dvd_card _).trans hQ
    have hcop := S₃.not_dvd_index
    change (S₃ : Subgroup Q).index ≤ 4
    generalize (S₃ : Subgroup Q).index = d at hdvd hcop ⊢
    have hd : d ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases d <;> omega
  have hsum : Nat.card (A ⊕ B) ≤ 7 := by
    rw [Nat.card_sum]
    omega
  let ι : A ⊕ B ↪ Fin 7 := (Finite.equivFin (A ⊕ B)).toEmbedding.trans (Fin.castLEEmb hsum)
  refine ⟨((Perm.viaEmbeddingHom ι).comp (Perm.sumCongrHom A B)).comp act, ?_⟩
  exact ((Perm.viaEmbeddingHom_injective ι).comp Perm.sumCongrHom_injective).comp hact

/-- A `5`-group moves no point whose orbit fits in a set of at most three
elements. -/
private theorem smul_eq_of_orbit_ncard_le_three {K β : Type*} [Group K] [MulAction K β]
    [Finite β] (hK : IsPGroup 5 K) (y : β) (hy : (orbit K y).ncard ≤ 3) (k : K) :
    k • y = y := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨e, he⟩ := hK.card_orbit y
  rw [← Nat.card_coe_set_eq, he] at hy
  have he0 : e = 0 := by
    by_contra hne
    have h5 : 5 ≤ 5 ^ e := Nat.le_self_pow hne 5
    omega
  rw [he0, pow_zero] at he
  have hsub : Subsingleton (orbit K y) := (Nat.card_eq_one_iff_unique.mp he).1
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨k • y, mem_orbit y k⟩ : orbit K y) ⟨y, mem_orbit_self y⟩)

/-- A transitive group of degree nine with order divisible by five is primitive:
an element of order five would have to fix each block of a system of three
blocks of size three, and then fix each point. -/
private theorem isPreprimitive_nine_of_five_dvd_card (G : Subgroup (Perm (Fin 9)))
    [IsPretransitive G (Fin 9)] (h5 : 5 ∣ Nat.card G) : IsPreprimitive G (Fin 9) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 h5
  have hK : IsPGroup 5 (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  let γ : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  refine { isTrivialBlock_of_isBlock := fun {T} hT => ?_ }
  rcases T.eq_empty_or_nonempty with hempty | hne
  · left
    rw [hempty]
    exact Set.subsingleton_empty
  have hprod := hT.ncard_block_mul_ncard_orbit_eq hne
  rw [Nat.card_fin] at hprod
  obtain ⟨s, hs⟩ : ∃ s, T.ncard = s := ⟨_, rfl⟩
  rw [hs] at hprod
  have hs9 : s ∣ 9 := Dvd.intro _ hprod
  have hsle : s ≤ 9 := Nat.le_of_dvd (by norm_num) hs9
  have hspos : 0 < s := hs ▸ (Set.ncard_pos (Set.toFinite T)).mpr hne
  interval_cases s
  · left
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hs
    exact Set.subsingleton_singleton
  · omega
  · exfalso
    have horbit : (orbit G T).ncard = 3 := by omega
    -- The element `g` fixes each translate of the block.
    have hblock : ∀ C ∈ orbit G T, g • C = C := by
      intro C hC
      have hsub : orbit (Subgroup.zpowers g) C ⊆ orbit G T := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨h, rfl⟩ := hC
        exact ⟨(k : G) * h, mul_smul (k : G) h T⟩
      exact smul_eq_of_orbit_ncard_le_three hK C
        ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans horbit.le) γ
    -- Hence `g` fixes each point.
    have hpoint : ∀ x : Fin 9, g • x = x := by
      intro x
      obtain ⟨b, hb⟩ := hne
      obtain ⟨h, rfl⟩ := exists_smul_eq G b x
      have hfixC := hblock (h • T) (mem_orbit T h)
      have hle : Subgroup.zpowers g ≤ stabilizer G (h • T) :=
        Subgroup.zpowers_le.mpr (mem_stabilizer_iff.mpr hfixC)
      have hsub : orbit (Subgroup.zpowers g) (h • b) ⊆ h • T := by
        rintro _ ⟨k, rfl⟩
        have hk : (k : G) • (h • T) = h • T := mem_stabilizer_iff.mp (hle k.property)
        change (k : G) • (h • b) ∈ h • T
        rw [← hk]
        exact Set.smul_mem_smul_set (Set.smul_mem_smul_set hb)
      have hcard : (h • T).ncard = 3 := by
        rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective h), hs]
      exact smul_eq_of_orbit_ncard_le_three hK (h • b)
        ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard.le) γ
    have hone : g = 1 := Subtype.ext (Equiv.ext hpoint)
    rw [hone, orderOf_one] at hg
    omega
  all_goals first
    | omega
    | right
      exact (Set.eq_univ_iff_ncard T).mpr (by rw [hs, Nat.card_fin])

/-- A transitive group of degree nine with order divisible by five has order
divisible by seven: it is primitive and contains a `5`-cycle, so Jordan's
argument makes it `5`-transitive. -/
private theorem seven_dvd_card_of_five_dvd_card (G : Subgroup (Perm (Fin 9)))
    [IsPretransitive G (Fin 9)] (h5 : 5 ∣ Nat.card G) : 7 ∣ Nat.card G := by
  have hprim := isPreprimitive_nine_of_five_dvd_card G h5
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 h5
  have hσ : orderOf (g : Perm (Fin 9)) = 5 := (Subgroup.orderOf_coe g).trans hg
  obtain ⟨r, hr⟩ := Perm.cycleType_prime_order (hσ.symm ▸ Nat.prime_five)
  have hle := Perm.sum_cycleType_le (g : Perm (Fin 9))
  rw [hr, hσ, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hle
  obtain rfl : r = 0 := by omega
  rw [hσ] at hr
  have hcycle : (g : Perm (Fin 9)).IsCycle := Perm.card_cycleType_eq_one.mp (by rw [hr]; rfl)
  have hsupp : (g : Perm (Fin 9)).support.card = 5 := by
    rw [← Perm.sum_cycleType, hr]
    rfl
  have hsuppSet : ((g : Perm (Fin 9)).support : Set (Fin 9)).ncard = 5 := by
    rw [Set.ncard_coe_finset, hsupp]
  have hcompl : (((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ).ncard = 3 + 1 := by
    rw [Set.ncard_compl, hsuppSet, Nat.card_fin]
  have : IsPretransitive (fixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ)
      (SubMulAction.ofFixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ) :=
    Perm.isPretransitive_of_isCycle_mem hcycle g.property
  have hlocal : IsPreprimitive (fixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ)
      (SubMulAction.ofFixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ) := by
    apply IsPreprimitive.of_prime_card
    have hcard : Nat.card (SubMulAction.ofFixingSubgroup G
        ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ) = 5 := by
      rw [← hsuppSet, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        simp [SubMulAction.mem_ofFixingSubgroup_iff])
    rw [hcard]
    exact Nat.prime_five
  have hmulti := hprim.isMultiplyPreprimitive hcompl (by rw [Nat.card_fin]; norm_num) hlocal
  have htrans : IsMultiplyPretransitive G (Fin 9) 5 :=
    IsMultiplyPreprimitive.isMultiplyPretransitive G (Fin 9) (3 + 2)
  have hidx := IsMultiplyPretransitive.index_of_fixingSubgroup_eq (G := G)
    ((g : Perm (Fin 9)).support : Set (Fin 9)) (by rw [hsuppSet]; exact htrans)
  rw [hsuppSet, Nat.card_fin] at hidx
  have h7 : 7 ∣ (fixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))).index := by
    rw [hidx]
    decide
  exact h7.trans (Subgroup.index_dvd_card _)

/-- A subgroup of order seven of a faithful group of degree nine has normalizer of
order dividing `84 = 14 · 6`: the centralizing part embeds in the centralizer of a
`7`-cycle in the symmetric group, and the rest acts by automorphisms of a cyclic
group of order seven. -/
private theorem card_normalizer_dvd_eightyFour {G : Type} [Group G] [Finite G]
    [MulAction G (Fin 9)] [FaithfulSMul G (Fin 9)] (P : Subgroup G) (hP : Nat.card P = 7) :
    Nat.card (Subgroup.normalizer (P : Set G)) ∣ 84 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : IsCyclic P := isCyclic_of_prime_card hP
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  have hρ : Function.Injective (MulAction.toPermHom G (Fin 9)) :=
    fun a b hab => MulAction.toPerm_injective hab
  have hσ : orderOf (MulAction.toPermHom G (Fin 9) (x : G)) = 7 := by
    rw [orderOf_injective _ hρ, Subgroup.orderOf_coe, hx]
  obtain ⟨r, hr⟩ := Perm.cycleType_prime_order (hσ.symm ▸ Nat.prime_seven)
  have hle := Perm.sum_cycleType_le (MulAction.toPermHom G (Fin 9) (x : G))
  rw [hr, hσ, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hle
  obtain rfl : r = 0 := by omega
  rw [hσ] at hr
  have hcent : Nat.card (Subgroup.centralizer {MulAction.toPermHom G (Fin 9) (x : G)}) = 14 := by
    rw [Perm.nat_card_centralizer, hr]
    rfl
  -- Split the normalizer through its conjugation action on `P`.
  have hsplit := Subgroup.card_ker_mul_card_range (Subgroup.normalizerMonoidHom P)
  have hrange : Nat.card (Subgroup.normalizerMonoidHom P).range ∣ 6 := by
    have h := Subgroup.card_subgroup_dvd_card (Subgroup.normalizerMonoidHom P).range
    rwa [IsCyclic.card_mulAut, hP, Nat.totient_prime Nat.prime_seven] at h
  have hker : Nat.card (Subgroup.normalizerMonoidHom P).ker ∣ 14 := by
    rw [← hcent]
    let into : (Subgroup.normalizerMonoidHom P).ker →*
        Subgroup.centralizer {MulAction.toPermHom G (Fin 9) (x : G)} :=
      ((MulAction.toPermHom G (Fin 9)).comp ((Subgroup.normalizer (P : Set G)).subtype.comp
        (Subgroup.normalizerMonoidHom P).ker.subtype)).codRestrict _ fun k => by
          refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
          have hk := congrArg (fun f : MulAut P => ((f x : P) : G)) (MonoidHom.mem_ker.mp k.property)
          change ((k : Subgroup.normalizer (P : Set G)) : G) * (x : G) *
            ((k : Subgroup.normalizer (P : Set G)) : G)⁻¹ = (x : G) at hk
          have hcomm : ((k : Subgroup.normalizer (P : Set G)) : G) * (x : G) =
              (x : G) * ((k : Subgroup.normalizer (P : Set G)) : G) := by
            calc ((k : Subgroup.normalizer (P : Set G)) : G) * (x : G)
                = ((k : Subgroup.normalizer (P : Set G)) : G) * (x : G) *
                    ((k : Subgroup.normalizer (P : Set G)) : G)⁻¹ *
                      ((k : Subgroup.normalizer (P : Set G)) : G) :=
                  (inv_mul_cancel_right _ _).symm
              _ = (x : G) * ((k : Subgroup.normalizer (P : Set G)) : G) := by rw [hk]
          simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
          rw [← map_mul, hcomm, map_mul]
    refine Subgroup.card_dvd_of_injective into fun k l hkl => ?_
    have h := congrArg Subtype.val hkl
    exact Subtype.ext (Subtype.ext (hρ h))
  rw [← hsplit, show (84 : ℕ) = 14 * 6 from rfl]
  exact mul_dvd_mul hker hrange

/-- If a normal subgroup `S` of a faithful group of degree nine has order divisible
by seven, then the quotient by `S` has order dividing twelve. A Sylow
`7`-subgroup of `S` has order seven, and the Frattini argument writes the group
as its normalizer times `S`. -/
theorem card_quotient_dvd_twelve_of_seven_dvd {G : Type} [Group G] [Finite G]
    [MulAction G (Fin 9)] [FaithfulSMul G (Fin 9)] (S : Subgroup G) [S.Normal]
    (hseven : 7 ∣ Nat.card S) : Nat.card (G ⧸ S) ∣ 12 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hG : Nat.card G ∣ 362880 := by
    have hperm : Nat.card G ∣ Nat.card (Perm (Fin 9)) :=
      Subgroup.card_dvd_of_injective (MulAction.toPermHom G (Fin 9))
        (fun a b hab => MulAction.toPerm_injective hab)
    rwa [Nat.card_eq_fintype_card (α := Perm (Fin 9)), Fintype.card_perm,
      Fintype.card_fin] at hperm
  let P : Sylow 7 S := default
  let P' : Subgroup G := (P : Subgroup S).map S.subtype
  have hP'card : Nat.card P' = 7 := by
    rw [Subgroup.card_map_of_injective S.subtype_injective, P.card_eq_multiplicity]
    have hpos : 0 < (Nat.card S).factorization 7 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_seven Nat.card_pos.ne' hseven
    have hsmall : (Nat.card S).factorization 7 ≤ 1 := by
      by_contra hbig
      have h49 : 7 ^ 2 ∣ 362880 :=
        ((pow_dvd_pow 7 (by omega)).trans (Nat.ordProj_dvd _ 7)).trans
          ((Subgroup.card_subgroup_dvd_card S).trans hG)
      norm_num at h49
    rw [show (Nat.card S).factorization 7 = 1 by omega, pow_one]
  have hfrattini := Sylow.normalizer_sup_eq_top P
  have hN := card_normalizer_dvd_eightyFour P' hP'card
  have hindex : Nat.card (G ⧸ S) = S.relIndex (Subgroup.normalizer (P' : Set G)) := by
    change S.index = _
    rw [← Subgroup.relIndex_top_right, ← hfrattini, Subgroup.relIndex_sup_right]
  have hmul := (S.subgroupOf (Subgroup.normalizer (P' : Set G))).card_mul_index
  have hseven' : 7 ∣ Nat.card (S.subgroupOf (Subgroup.normalizer (P' : Set G))) := by
    have hinner : P'.subgroupOf (Subgroup.normalizer (P' : Set G)) ≤
        S.subgroupOf (Subgroup.normalizer (P' : Set G)) :=
      fun y hy => Subgroup.map_subtype_le (P : Subgroup S) hy
    have hcardP : Nat.card (P'.subgroupOf (Subgroup.normalizer (P' : Set G))) = 7 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv, hP'card]
    exact hcardP ▸ Subgroup.card_dvd_of_le hinner
  obtain ⟨c, hc⟩ := hseven'
  rw [hindex]
  rw [← hmul, hc] at hN
  have hcancel : c * S.relIndex (Subgroup.normalizer (P' : Set G)) ∣ 12 := by
    refine Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 7) ?_
    rw [← mul_assoc]
    exact hN
  exact (dvd_mul_left _ c).trans hcancel

/-- A nonabelian minimal normal subgroup of order divisible by seven in a group of
degree nine gives a strict semisimple cover by a group on seven labels. -/
theorem hasStrictSemisimpleCover_nine_of_seven_dvd
    (U : Subgroup (Perm (Fin 9))) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hseven : 7 ∣ Nat.card M) : HasStrictSemisimpleCover U := by
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  obtain ⟨φ, hφ⟩ := exists_injective_perm_seven_of_card_dvd_twelve (U ⧸ M)
    (card_quotient_dvd_twelve_of_seven_dvd M hseven)
  let back : φ.range ≃* U ⧸ M := (MonoidHom.ofInjective hφ).symm
  exact HasStrictSemisimpleCover.of_quotient_cover U M D (by norm_num) φ.range back.toMonoidHom
    back.surjective

/-- The seven-label cover saves two labels in the odd degree nine. -/
theorem hasTwoLabelComparator_nine_of_seven_dvd
    (U : Subgroup (Perm (Fin 9))) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hseven : 7 ∣ Nat.card M) : HasTwoLabelComparator U :=
  hasTwoLabelComparator_of_odd_strict_cover ⟨4, rfl⟩ U
    (hasStrictSemisimpleCover_nine_of_seven_dvd U M hmin hnc hseven)

/-- In a primitive group of degree nine, a nonabelian minimal normal subgroup of
order divisible by five is transitive, hence has order divisible by seven, and so
gives a strict semisimple cover. -/
theorem hasStrictSemisimpleCover_nine_of_five_dvd
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9)) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hfive : 5 ∣ Nat.card M) : HasStrictSemisimpleCover U := by
  refine hasStrictSemisimpleCover_nine_of_seven_dvd U M hmin hnc ?_
  have hM : IsPretransitive M (Fin 9) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  have hcard : Nat.card (M.map U.subtype) = Nat.card M :=
    Subgroup.card_map_of_injective U.subtype_injective
  have : IsPretransitive (M.map U.subtype) (Fin 9) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨m, hm⟩ := hM.exists_smul_eq x y
    exact ⟨⟨(m : U), Subgroup.mem_map_of_mem _ m.property⟩, hm⟩
  rw [← hcard] at hfive ⊢
  exact seven_dvd_card_of_five_dvd_card _ hfive

/-- A divisor of `9! = 2⁷ · 3⁴ · 5 · 7` prime to five and seven only involves the
primes two and three. -/
private theorem exists_two_three_pow_of_dvd_factorial_nine (n : ℕ) (hn : n ∣ 362880)
    (h5 : ¬5 ∣ n) (h7 : ¬7 ∣ n) : ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  have hcop : Nat.Coprime n 35 := by
    have c5 : Nat.Coprime n 5 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5)
    have c7 : Nat.Coprime n 7 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr h7)
    exact Nat.Coprime.mul_right c5 c7
  have hsmooth : n ∣ 2 ^ 7 * 3 ^ 4 :=
    hcop.dvd_of_dvd_mul_right (by norm_num at hn ⊢; exact hn)
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hsmooth
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hz
  exact ⟨a, b, rfl⟩

/-- A nonabelian minimal normal subgroup of a primitive group of degree nine gives
a strict semisimple cover, unless its order only involves the primes two and
three. -/
theorem hasStrictSemisimpleCover_or_card_two_three_of_primitive_nine
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) :
    HasStrictSemisimpleCover U ∨ ∃ a b : ℕ, Nat.card M = 2 ^ a * 3 ^ b := by
  by_cases h5 : 5 ∣ Nat.card M
  · exact Or.inl (hasStrictSemisimpleCover_nine_of_five_dvd U hU M hmin hnc h5)
  by_cases h7 : 7 ∣ Nat.card M
  · exact Or.inl (hasStrictSemisimpleCover_nine_of_seven_dvd U M hmin hnc h7)
  refine Or.inr (exists_two_three_pow_of_dvd_factorial_nine _ ?_ h5 h7)
  have hU9 : Nat.card U ∣ 362880 := by
    have hUperm : Nat.card U ∣ Nat.card (Perm (Fin 9)) := U.card_subgroup_dvd_card
    rwa [Nat.card_eq_fintype_card (α := Perm (Fin 9)), Fintype.card_perm,
      Fintype.card_fin] at hUperm
  exact (Subgroup.card_subgroup_dvd_card M).trans hU9

end Erdos1162
