module

public import Erdos1162.BinaryDegreeThirtyTwoElementaryCenterCore
public import Erdos1162.BinaryIndexTwoAmbientRank
public import Erdos1162.BinaryProperNormalSaving
public import Erdos1162.ElementarySixteenOffsetCarry
public import Erdos1162.PairKernelDimensionRankNine
public import Erdos1162.RelativeBurnsideSaturation
import Erdos1162.CyclicBlockCoordinateChange
import Erdos1162.DegreeEightOrdinaryRank
import Erdos1162.NumberedGroup
import Mathlib.Tactic

/-!
# Normal generation with an elementary abelian sixteen-block group

Nine normal generators in a proper subgroup force equality in the bounds on
the kernel and image. The two augmentation layers then control squares.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ElementarySixteenMoment

section Numbering

variable {X I : Type*} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (C : CyclicBlockCoordinates U 2 I) [IsPretransitive C.blockPerm.range I]

/-- Numbering the points and blocks preserves the block action and identifies its kernel
and image through the ambient and block-group isomorphisms. -/
private theorem exists_numbered_blockCoordinates
    (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1) :
    ∃ (V : Subgroup (Perm (Fin (Nat.card X)))) (D : CyclicBlockCoordinates V 2 (Fin 16))
      (e : U ≃* V) (b : C.blockPerm.range ≃* D.blockPerm.range),
      IsPretransitive D.blockPerm.range (Fin 16) ∧
      (∀ v : V, D.blockPerm v ^ 2 = 1) ∧ C.blockKernel.map e.toMonoidHom = D.blockKernel ∧
      ∀ u : U, b (C.blockPerm.rangeRestrict u) = D.blockPerm.rangeRestrict (e u) := by
  let e := Finite.equivFin X
  let b := Finite.equivFinOfCardEq hI
  let A := C.reindex b
  let V := numberedGroup U e
  let φ := numberedGroupEquiv U e
  let D : CyclicBlockCoordinates V 2 (Fin 16) :=
    { coordinateEquiv := A.coordinateEquiv.trans e
      exists_apply_coordinateEquiv := by
        intro g hg
        change g ∈ (numberedPermHom U e).range at hg
        obtain ⟨u, rfl⟩ := hg
        refine ⟨A.blockPerm u, A.displacement u, fun i a => ?_⟩
        change numberedPermHom U e u (e (A.coordinateEquiv (i, a))) =
          e (A.coordinateEquiv (A.blockPerm u i, a + A.displacement u i))
        rw [numberedPermHom_apply]
        exact congrArg e (A.apply_coordinateEquiv u i a) }
  have hperm (u : U) : D.blockPerm (φ u) =
      numberedPermHom C.blockPerm.range b (C.blockPerm.rangeRestrict u) := by
    apply Equiv.ext
    intro j
    obtain ⟨i, rfl⟩ := b.surjective j
    change (A.coordinateEquiv.symm (e.symm (numberedPermHom U e u (e (A.basePoint (b i)))))).1 =
      numberedPermHom C.blockPerm.range b (C.blockPerm.rangeRestrict u) (b i)
    rw [numberedPermHom_apply, e.symm_apply_apply, numberedPermHom_apply]
    change (C.reindex b).blockPerm u (b i) = b (C.blockPerm u i)
    rw [C.reindex_blockPerm b u, Equiv.permCongr_apply, b.symm_apply_apply]
  have hrange : D.blockPerm.range = numberedGroup C.blockPerm.range b := by
    ext g
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := φ.surjective v
      exact ⟨C.blockPerm.rangeRestrict u, (hperm u).symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨u, rfl⟩ := C.blockPerm.rangeRestrict_surjective t
      exact ⟨φ u, hperm u⟩
  let ψ := (numberedGroupEquiv C.blockPerm.range b).trans (MulEquiv.subgroupCongr hrange.symm)
  have hπ (u : U) : ψ (C.blockPerm.rangeRestrict u) = D.blockPerm.rangeRestrict (φ u) :=
    Subtype.ext (hperm u).symm
  refine ⟨V, D, φ, ψ, ?_, ?_, ?_, hπ⟩
  · rw [hrange]
    infer_instance
  · intro v
    obtain ⟨u, rfl⟩ := φ.surjective v
    rw [hperm]
    change (b.permCongrHom (C.blockPerm u)) ^ 2 = 1
    rw [← map_pow, hsq, map_one]
  · ext v
    obtain ⟨u, rfl⟩ := φ.surjective v
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    change u ∈ C.blockPerm.ker ↔ φ u ∈ D.blockPerm.ker
    rw [← MonoidHom.ker_rangeRestrict C.blockPerm, ← MonoidHom.ker_rangeRestrict D.blockPerm,
      MonoidHom.mem_ker, MonoidHom.mem_ker, ← hπ, ← map_one ψ]
    exact ψ.injective.eq_iff.symm

end Numbering

section NumberedProofs

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (C : CyclicBlockCoordinates U 2 I) [IsPretransitive C.blockPerm.range I]

private theorem normalGenerationNumber_saturation_of_elementary_sixteen_numbered
    (hU : IsPGroup 2 U) (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hrank : Group.rank U ≤ 9) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hN : 9 ≤ normalGenerationNumber N) :
    let P := N.map C.blockPerm.rangeRestrict
    let B := N ⊓ C.blockKernel
    P ≠ ⊤ ∧ normalGenerationNumber P = 3 ∧ Nat.card P = 8 ∧ P.index = 2 ∧
      normalGenerationNumber B = 6 ∧
      relativeBurnsideDenominator B = relativeBurnsideDenominator N ⊓ B ∧
      ⁅C.blockKernel, N⁆ ≤ relativeBurnsideDenominator B := by
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance f C.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  have hP : P ≠ ⊤ := by
    intro hfull
    have h := C.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hproper
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  obtain ⟨i⟩ : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  have htop : Nat.card C.blockPerm.range = 16 :=
    (C.card_top_range_of_elementary i hsq).trans hI
  have himage : normalGenerationNumber P ≤ 3 :=
    normalGen_proper_le_log_of_card P hP (by decide : 0 < 4) htop
  have hker : f.ker = C.blockKernel := MonoidHom.ker_rangeRestrict C.blockPerm
  have hB : normalGenerationNumber (N ⊓ f.ker) ≤ 6 := by
    rw [hker]
    exact C.normalGen_le_choose_half_of_le_ker hU 4 hI _ inf_le_right
  have htop₂ := hU.of_surjective f C.blockPerm.rangeRestrict_surjective
  obtain ⟨hBgen, hPgen, hdenom, hcomm⟩ :=
    relativeBurnside_saturation_of_intersection_image f C.blockPerm.rangeRestrict_surjective
      hU N 6 3 hN hB himage
  have hPlo : 8 ≤ Nat.card P := by
    have hdvd := (relativeBurnsideDenominator P).relIndex_dvd_card (K := P)
    rw [relativeBurnside_relIndex_eq_pow_normalGen htop₂ P, hPgen] at hdvd
    exact Nat.le_of_dvd Nat.card_pos hdvd
  have hPidx : 2 ≤ P.index := P.one_lt_index_of_ne_top hP
  have hmul := P.index_mul_card
  rw [htop] at hmul
  have hPcard : Nat.card P = 8 := by
    have h := Nat.mul_le_mul_right (Nat.card P) hPidx
    rw [hmul] at h
    omega
  have hindex : P.index = 2 := by
    rw [hPcard] at hmul
    omega
  rw [hker] at hBgen hdenom hcomm
  exact ⟨hP, hPgen, hPcard, hindex, hBgen, hdenom, hcomm⟩

omit [Finite I] [IsPretransitive C.blockPerm.range I] in
/-- In regular coordinates, a kernel subgroup with six ambient normal generators occupies the
second augmentation layer, and its relative Frattini denominator occupies the third. -/
private theorem normalSpace_map_eq_second_and_relativeDenominator_map_eq_third
    (hU : IsPGroup 2 U) (e : I ≃ BitVec 4) (c : C.blockPerm.range → BitVec 4)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (B : Subgroup U) [B.Normal] (hBK : B ≤ C.blockKernel) (hB : normalGenerationNumber B = 6) :
    let L := elementarySixteenLabelMap e
    let D := relativeBurnsideDenominator B
    (C.normalSpace B hBK).map L.toLinearMap = second ∧
      (C.normalSpace D ((relativeBurnsideDenominator_le B).trans hBK)).map L.toLinearMap = third := by
  let L := elementarySixteenLabelMap e
  let M := C.normalSpace B hBK
  let W := M.map L.toLinearMap
  let D := relativeBurnsideDenominator B
  have hDB : D ≤ B := relativeBurnsideDenominator_le B
  have hDK : D ≤ C.blockKernel := hDB.trans hBK
  have hW := elementarySixteenLabelMap_stable e c hc he (C.normalSpace_stable B hBK)
  have hAug : (C.normalSpace D hDK).map L.toLinearMap = augmentation W := by
    rw [C.normalSpace_relativeDenominator_eq_augmentation B hBK]
    exact elementarySixteenLabelMap_augmentation e c hc he M
  have hcard : Nat.card W = 64 * Nat.card (augmentation W) := by
    rw [← hAug, ← Nat.card_congr (L.submoduleMap M).toEquiv,
      ← Nat.card_congr (L.submoduleMap (C.normalSpace D hDK)).toEquiv,
      C.card_normalSpace_eq B hBK, C.card_normalSpace_eq D hDK]
    have h := D.relIndex_mul_card B
    rw [inf_of_le_left hDB] at h
    change (relativeBurnsideDenominator B).relIndex B * Nat.card D = Nat.card B at h
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU B, hB] at h
    exact h.symm
  change W = second ∧ (C.normalSpace D hDK).map L.toLinearMap = third
  rw [hAug]
  exact ElementarySixteenHeadSix.eq_second_and_augmentation_eq_third W hW hcard

private theorem ten_le_rank_of_nine_le_normalGenerationNumber_of_elementary_sixteen_numbered
    (hU : IsPGroup 2 U) (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hN : 9 ≤ normalGenerationNumber N) :
    10 ≤ Group.rank U := by
  by_contra! hrank
  obtain ⟨hP, _, hPcard, hPidx, hB, hdenom, hcomm⟩ :=
    C.normalGenerationNumber_saturation_of_elementary_sixteen_numbered hU hI hsq (by omega) N hproper hN
  let B := N ⊓ C.blockKernel
  let D := relativeBurnsideDenominator B
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  change Nat.card P = 8 at hPcard
  let : D.Normal := by
    unfold D relativeBurnsideDenominator
    infer_instance
  have hker : f.ker = C.blockKernel := MonoidHom.ker_rangeRestrict C.blockPerm
  have hBK : B ≤ C.blockKernel := inf_le_right
  have hDK : D ≤ C.blockKernel := (relativeBurnsideDenominator_le B).trans hBK
  have htopSq (g : C.blockPerm.range) : g ^ 2 = 1 := by
    obtain ⟨u, rfl⟩ := C.blockPerm.rangeRestrict_surjective g
    exact Subtype.ext (hsq u)
  obtain ⟨i⟩ : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  obtain ⟨e, c, hc, he⟩ := elementarySixteen_xor_chart i hI htopSq
  let L := elementarySixteenLabelMap e
  obtain ⟨hsecond, hthird⟩ :=
    C.normalSpace_map_eq_second_and_relativeDenominator_map_eq_third hU e c hc he B hBK hB
  change (C.normalSpace D hDK).map L.toLinearMap = third at hthird
  have hci : Function.Injective c := by
    apply (hc.bijective_of_nat_card_le _).1
    rw [C.card_top_range_of_elementary i hsq, hI,
      Nat.card_congr (BitVec.equivFin (m := 4)).toEquiv, Nat.card_fin]
    decide +kernel
  have hcmul (g h : C.blockPerm.range) : c (g * h) = c g ^^^ c h := by
    have h₁ := he (g * h) (e.symm 0#4)
    rw [Equiv.apply_symm_apply, BitVec.xor_zero, mul_smul, he, he,
      Equiv.apply_symm_apply, BitVec.xor_zero] at h₁
    exact h₁.symm
  have hc_one : c 1 = 0 := by
    simpa only [one_mul, BitVec.xor_self, BitVec.ofNat_eq_ofNat] using hcmul 1 1
  obtain ⟨t, p, q, ht, hp, hq, ht0, hp0, hq0, htp, htq, hpq, htpq⟩ :=
    exists_three_xor_directions_of_proper P hP (by omega) c hci hcmul
  obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hp
  obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hq
  obtain ⟨u, rfl⟩ := C.blockPerm.rangeRestrict_surjective t
  have hu : u ∉ N := fun h => ht (Subgroup.mem_map_of_mem f h)
  -- Two directions of the image detect membership in the second layer.
  have hKB : C.blockKernel ≤ B := by
    apply C.le_of_normalSpace_le le_rfl hBK
    intro z hz
    change ∃ k : C.blockKernel, C.displacement (k : U) = z at hz
    obtain ⟨k, rfl⟩ := hz
    have hk : (k : U) ∈ C.blockKernel := k.property
    have hkf : c (f k) = 0 := by rw [MonoidHom.mem_ker.mp (hker.symm ▸ hk), hc_one]
    have hdiff (y : U) (hy : y ∈ N) :
        delta (c (f y)) (L (C.displacement k)) ∈ third := by
      have hyk := hcomm (Subgroup.commutator_mem_commutator hk hy)
      have h := C.sixteen_mixed_delta_mem_of_commutator_mem e c he D hDK k y hyk
      change delta (c (f y)) (L (C.displacement k)) +
        delta (c (f k)) (L (C.displacement y)) ∈ _ at h
      have hzero (z : Vector) : delta 0 z = 0 := by
        ext x
        change z (0#4 ^^^ x) + z x = 0
        rw [BitVec.zero_xor]
        exact (show ∀ a : ZMod 2, a + a = 0 by decide +kernel) _
      rw [← hthird]
      simpa only [hkf, hzero, add_zero] using h
    have hvw := mem_second_of_two_deltas_mem_third _ _ hp0 hq0 hpq _
      (hdiff v hv) (hdiff w hw)
    rw [← hsecond] at hvw
    obtain ⟨z, hz, hzk⟩ := Submodule.mem_map.mp hvw
    exact L.injective hzk ▸ hz
  have hKN : C.blockKernel ≤ N := hKB.trans inf_le_left
  have hindex : N.index = 2 := by
    have h := N.index_map_eq C.blockPerm.rangeRestrict_surjective (hker ▸ hKN)
    exact h.symm.trans hPidx
  have hsquare (y : U) : y ^ 2 ∈ C.blockKernel := by
    change C.blockPerm (y ^ 2) = 1
    rw [map_pow, hsq]
  have hsecondSquare (y : U) : delta (c (f y)) (L (C.displacement y)) ∈ second := by
    rw [← C.sixteen_bits_square_eq_delta e c he y (hsquare y), ← hsecond]
    exact Submodule.mem_map.mpr ⟨_, ⟨⟨y ^ 2, hKB (hsquare y)⟩, rfl⟩, rfl⟩
  -- Mixed commutators with the two image lifts control the outside square.
  let : IsMulCommutative C.blockPerm.range :=
    IsMulCommutative.of_comm fun a b =>
      (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_iff_pow_eq_one.mpr (htopSq g)) a b).eq
  have hmixed (y : U) (hy : y ∈ N) :
      delta (c (f y)) (L (C.displacement u)) + delta (c (f u)) (L (C.displacement y)) ∈ third := by
    have hKNcomm : ⁅u, y⁆ ∈ C.blockKernel := by
      rw [← hker, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm' _ _
    have hNcomm : ⁅u, y⁆ ∈ relativeBurnsideDenominator N :=
      commutator_le_relativeBurnsideDenominator ⊤ N
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) hy)
    have hDcomm : ⁅u, y⁆ ∈ D := by
      change ⁅u, y⁆ ∈ relativeBurnsideDenominator B
      rw [hdenom]
      exact ⟨hNcomm, hKB hKNcomm⟩
    rw [← hthird]
    exact C.sixteen_mixed_delta_mem_of_commutator_mem e c he D hDK u y hDcomm
  have hdelta := square_mem_third_of_mixed _ _ _ ht0 hp0 hq0 htp htq hpq htpq _ _ _
    (hsecondSquare u) (hsecondSquare v) (hsecondSquare w) (hmixed v hv) (hmixed w hw)
  rw [← hthird, ← C.sixteen_bits_square_eq_delta e c he u (hsquare u)] at hdelta
  obtain ⟨z, hz, hdu⟩ := Submodule.mem_map.mp hdelta
  change ∃ d : D, C.displacement (d : U) = z at hz
  obtain ⟨d, rfl⟩ := hz
  have heq : (⟨(d : U), hDK d.property⟩ : C.blockKernel) = ⟨u ^ 2, hsquare u⟩ :=
    C.displacementVector_injective (congrArg Multiplicative.ofAdd (L.injective hdu))
  have hd : (d : U) = u ^ 2 := congrArg Subtype.val heq
  have hDsq : u ^ 2 ∈ D := hd ▸ d.property
  have hNsq := relativeBurnsideDenominator_mono (inf_le_left : B ≤ N) hDsq
  have h := normalGen_succ_le_rank_of_index_two hU N hindex hu hNsq
  omega

private theorem card_center_quotient_le_two_pow_eight_of_elementary_sixteen_numbered
    (C : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive C.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hK : Nat.card C.blockKernel ≤ 2 ^ 11) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ a b : U ⧸ N, a * b = b * a) : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2 ^ 8 := by
  let f := C.blockPerm.rangeRestrict
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (U ⧸ N)
  let T := Z.comap q
  let B := C.blockKernel ⊓ T
  let P := T.map f
  let : B.Normal := by
    dsimp [B, T, Z]
    infer_instance
  have hker : f.ker = C.blockKernel := MonoidHom.ker_rangeRestrict C.blockPerm
  have hqker : q.ker = N := QuotientGroup.ker_mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hD : relativeBurnsideDenominator B ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨g, b⟩, rfl⟩ | ⟨b, rfl⟩)
    · have hcomm : q ⁅g, (b : U)⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact Subgroup.mem_center_iff.mp b.property.2 (q g)
      exact hqker ▸ MonoidHom.mem_ker.mpr hcomm
    · change (b : U) ^ 2 ∈ N
      rw [C.pow_eq_one_of_mem_blockKernel b.property.1]
      exact N.one_mem
  have hTZ : T.map q = Z := Subgroup.map_comap_eq_self_of_surjective hq Z
  have hZT : Nat.card Z = N.relIndex T := by
    have h := Subgroup.relIndex_ker T q
    rw [hqker, hTZ] at h
    exact h.symm
  have hBT : B.relIndex T = Nat.card P := by
    change (C.blockKernel ⊓ T).relIndex T = Nat.card (T.map f)
    rw [Subgroup.inf_relIndex_right, ← hker]
    exact Subgroup.relIndex_ker T f
  -- The two relative indices account for the pair kernel and the block image.
  have hbound : Nat.card Z ≤ 2 ^ normalGenerationNumber B * Nat.card P := calc
    Nat.card Z = N.relIndex T := hZT
    _ ≤ (relativeBurnsideDenominator B).relIndex T :=
      Subgroup.relIndex_le_of_le_left hD Subgroup.index_ne_zero_of_finite
    _ = (relativeBurnsideDenominator B).relIndex B * B.relIndex T :=
      (Subgroup.relIndex_mul_relIndex (relativeBurnsideDenominator B) B T
        (relativeBurnsideDenominator_le B) inf_le_right).symm
    _ = 2 ^ normalGenerationNumber B * Nat.card P :=
      congrArg₂ (· * ·) (relativeBurnside_relIndex_eq_pow_normalGen hU B) hBT
  have hsize : Nat.card C.blockPerm.range = 16 :=
    (C.card_top_range_of_elementary 0 hsq).trans (Nat.card_fin 16)
  have hPmul := P.index_mul_card
  rw [hsize] at hPmul
  have hhead : normalGenerationNumber B ≤ 6 :=
    C.normalGen_le_choose_half_of_le_ker hU 4 (Nat.card_fin 16) B inf_le_left
  by_cases hB : normalGenerationNumber B = 6
  · have hBcard : Nat.card B = 2 ^ 11 :=
      C.elementary_normal_kernel_card_eq_2048_of_head_six (Nat.card_fin 16) hU hsq B
        inf_le_left hB
    have hBK : B = C.blockKernel :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (hK.trans_eq hBcard.symm)
    have hKT : C.blockKernel ≤ T := hBK ▸ (inf_le_right : B ≤ T)
    have hPidx : 4 ≤ P.index := by
      change 4 ≤ (T.map f).index
      rw [T.index_map_eq C.blockPerm.rangeRestrict_surjective (hker.symm ▸ hKT)]
      change 4 ≤ (Z.comap q).index
      rw [Z.index_comap_of_surjective hq]
      exact four_le_index_center_of_not_isMulCommutative
        (fun h => hnonab fun a b => mul_comm' a b)
    have hPcard : Nat.card P ≤ 4 := by
      have h : 4 * Nat.card P ≤ 16 := calc
        _ ≤ P.index * Nat.card P := Nat.mul_le_mul_right (Nat.card P) hPidx
        _ = 16 := hPmul
      exact Nat.le_of_mul_le_mul_left (c := 4) h (by decide)
    rw [hB] at hbound
    exact hbound.trans (Nat.mul_le_mul_left (2 ^ 6) hPcard)
  · have hP : P ≠ ⊤ := by
      intro hP
      have hsup : T ⊔ C.blockKernel = ⊤ := by
        rw [← hker, ← Subgroup.comap_map_eq, show T.map f = ⊤ from hP, Subgroup.comap_top]
      -- A full block image would make the abelian block kernel central in the quotient.
      let A := C.blockKernel.map q
      have hZA : Z ⊔ A = ⊤ := by
        have h := congrArg (Subgroup.map q) hsup
        rw [Subgroup.map_sup, Subgroup.map_top_of_surjective q hq, hTZ] at h
        exact h
      have hA : A ≤ Subgroup.centralizer (A : Set (U ⧸ N)) :=
        Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
      have hcentralizer : Subgroup.centralizer (A : Set (U ⧸ N)) = ⊤ :=
        top_unique (hZA ▸ sup_le (Subgroup.center_le_centralizer _) hA)
      have hAZ : A ≤ Z := Subgroup.centralizer_eq_top_iff_subset.mp hcentralizer
      have hZtop : Z = ⊤ := (sup_eq_left.mpr hAZ).symm.trans hZA
      exact hnonab fun a b =>
        Subgroup.mem_center_iff.mp (show b ∈ Z from hZtop ▸ Subgroup.mem_top b) a
    have hPidx : 2 ≤ P.index := P.one_lt_index_of_ne_top hP
    have hPcard : Nat.card P ≤ 8 := by
      have h : 2 * Nat.card P ≤ 16 := calc
        _ ≤ P.index * Nat.card P := Nat.mul_le_mul_right (Nat.card P) hPidx
        _ = 16 := hPmul
      exact Nat.le_of_mul_le_mul_left (c := 2) h (by decide)
    have hhead' : normalGenerationNumber B ≤ 5 :=
      Nat.le_of_lt_succ (lt_of_le_of_ne hhead hB)
    have hpow : 2 ^ normalGenerationNumber B ≤ 2 ^ 5 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hhead'
    have hproduct : 2 ^ normalGenerationNumber B * Nat.card P ≤ (2 ^ 5) * 8 :=
      Nat.mul_le_mul hpow hPcard
    exact hbound.trans hproduct

end NumberedProofs

section

variable {X I : Type*} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (C : CyclicBlockCoordinates U 2 I) [IsPretransitive C.blockPerm.range I]

/-- With an elementary sixteen-block group, a proper normal subgroup needing at least nine
normal generators in an ambient group of rank at most nine has block image of order eight,
index two and normal generation number three. The kernel intersection has normal generation
number six and the induced relative Frattini denominator, which contains the mixed commutators. -/
theorem normalGenerationNumber_saturation_of_elementary_sixteen
    (hU : IsPGroup 2 U) (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hrank : Group.rank U ≤ 9) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hN : 9 ≤ normalGenerationNumber N) :
    let P := N.map C.blockPerm.rangeRestrict
    let B := N ⊓ C.blockKernel
    P ≠ ⊤ ∧ normalGenerationNumber P = 3 ∧ Nat.card P = 8 ∧ P.index = 2 ∧
      normalGenerationNumber B = 6 ∧
      relativeBurnsideDenominator B = relativeBurnsideDenominator N ⊓ B ∧
      ⁅C.blockKernel, N⁆ ≤ relativeBurnsideDenominator B := by
  obtain ⟨V, D, e, b, htrans, hsq', hK, hπ⟩ := C.exists_numbered_blockCoordinates hI hsq
  let : IsPretransitive D.blockPerm.range (Fin 16) := htrans
  let N' := N.map e.toMonoidHom
  let : N'.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hproper' : N' ≠ ⊤ := by
    change e.mapSubgroup N ≠ ⊤
    rw [← e.mapSubgroup.map_top, e.mapSubgroup.injective.ne_iff]
    exact hproper
  rw [Group.rank_congr e] at hrank
  rw [← normalGenerationNumber_map_equiv e N] at hN
  obtain ⟨hP, hPgen, hPcard, hPidx, hBgen, hdenom, hcomm⟩ :=
    D.normalGenerationNumber_saturation_of_elementary_sixteen_numbered
      (hU.of_equiv e) (Nat.card_fin 16) hsq' hrank N' hproper' hN
  intro P B
  have hcomp : b.toMonoidHom.comp C.blockPerm.rangeRestrict =
      D.blockPerm.rangeRestrict.comp e.toMonoidHom := MonoidHom.ext hπ
  have hPmap : P.map b.toMonoidHom = N'.map D.blockPerm.rangeRestrict := by
    change (N.map C.blockPerm.rangeRestrict).map b.toMonoidHom =
      (N.map e.toMonoidHom).map D.blockPerm.rangeRestrict
    rw [Subgroup.map_map, Subgroup.map_map, hcomp]
  have hBmap : B.map e.toMonoidHom = N' ⊓ D.blockKernel := by
    change (N ⊓ C.blockKernel).map e.toMonoidHom = _
    rw [Subgroup.map_inf _ _ _ e.injective, hK]
  have hPgen' : normalGenerationNumber P = 3 :=
    (normalGenerationNumber_map_equiv b P).symm.trans
      ((congrArg normalGenerationNumber hPmap).trans hPgen)
  rw [← hPmap, Subgroup.card_map_of_injective (f := b.toMonoidHom) b.injective] at hPcard
  rw [← hPmap, Subgroup.index_map_of_bijective (f := b.toMonoidHom) b.bijective P] at hPidx
  have hBgen' : normalGenerationNumber B = 6 :=
    (normalGenerationNumber_map_equiv e B).symm.trans
      ((congrArg normalGenerationNumber hBmap).trans hBgen)
  refine ⟨?_, hPgen', hPcard, hPidx, hBgen', ?_, ?_⟩
  · intro heq
    exact hP (by rw [← hPmap, heq, Subgroup.map_top_of_surjective _ b.surjective])
  · apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [map_relativeBurnsideDenominator_of_surjective _ e.surjective, hBmap,
      Subgroup.map_inf _ _ _ e.injective, map_relativeBurnsideDenominator_of_surjective _
        e.surjective, hBmap]
    exact hdenom
  · apply (e.mapSubgroup.le_iff_le).mp
    change (⁅C.blockKernel, N⁆).map e.toMonoidHom ≤
      (relativeBurnsideDenominator B).map e.toMonoidHom
    rw [Subgroup.map_commutator, hK, map_relativeBurnsideDenominator_of_surjective _
      e.surjective, hBmap]
    exact hcomm

/-- A proper normal subgroup with at least nine normal generators forces ambient rank at
least ten when the transitive block group on sixteen blocks has exponent dividing two. -/
theorem ten_le_rank_of_nine_le_normalGenerationNumber_of_elementary_sixteen
    (hU : IsPGroup 2 U) (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hN : 9 ≤ normalGenerationNumber N) :
    10 ≤ Group.rank U := by
  obtain ⟨V, D, e, _, htrans, hsq', _, _⟩ := C.exists_numbered_blockCoordinates hI hsq
  let : IsPretransitive D.blockPerm.range (Fin 16) := htrans
  let N' := N.map e.toMonoidHom
  let : N'.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hproper' : N' ≠ ⊤ := by
    change e.mapSubgroup N ≠ ⊤
    rw [← e.mapSubgroup.map_top, e.mapSubgroup.injective.ne_iff]
    exact hproper
  rw [Group.rank_congr e]
  rw [← normalGenerationNumber_map_equiv e N] at hN
  exact D.ten_le_rank_of_nine_le_normalGenerationNumber_of_elementary_sixteen_numbered
    (hU.of_equiv e) (Nat.card_fin 16) hsq' N' hproper' hN

/-- For a transitive elementary group on sixteen blocks with block kernel of order at most
`2 ^ 11`, every nonabelian quotient has centre of order at most `2 ^ 8`. -/
theorem card_center_quotient_le_two_pow_eight_of_elementary_sixteen
    (C : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive C.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hK : Nat.card C.blockKernel ≤ 2 ^ 11) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ a b : U ⧸ N, a * b = b * a) : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2 ^ 8 := by
  obtain ⟨V, D, e, _, htrans, hsq', hmap, _⟩ :=
    C.exists_numbered_blockCoordinates (Nat.card_fin 16) hsq
  let : IsPretransitive D.blockPerm.range (Fin 16) := htrans
  let N' := N.map e.toMonoidHom
  let : N'.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  let q : U ⧸ N ≃* V ⧸ N' := QuotientGroup.congr N N' e rfl
  have hnonab' : ¬ ∀ a b : V ⧸ N', a * b = b * a := by
    intro h
    let : IsMulCommutative (V ⧸ N') := IsMulCommutative.of_comm h
    exact hnonab (isMulCommutative_iff.mp q.symm.surjective.isMulCommutative)
  rw [← Subgroup.card_map_of_injective (K := C.blockKernel) (f := e.toMonoidHom) e.injective,
    hmap] at hK
  rw [Nat.card_congr (Subgroup.centerCongr q).toEquiv]
  exact D.card_center_quotient_le_two_pow_eight_of_elementary_sixteen_numbered
    (hU.of_equiv e) hsq' hK N' hnonab'

end

end Erdos1162.CyclicBlockCoordinates
