module

public import Erdos1162.QuotientLogarithmBounds
public import Erdos1162.BinaryExtraspecialNormalFRank
import Erdos1162.BinaryAugmentationCard
import Erdos1162.BinaryExtraspecialNormalFEnvelopes
import Erdos1162.BinarySmallOrderStructure
import Mathlib.Tactic

/-! Quotient logarithm bounds for binary pair actions with extraspecial block group. -/

@[expose] public section

open Equiv Subgroup
open Erdos1162.ExtraspecialBinaryModule

namespace Erdos1162.CyclicBlockCoordinates

private theorem normalSpace_inf {X I : Type} {U : Subgroup (Perm X)}
    (C : CyclicBlockCoordinates U 2 I) {A B : Subgroup U}
    (hA : A ≤ C.blockKernel) (hB : B ≤ C.blockKernel) :
    C.normalSpace (A ⊓ B) (inf_le_left.trans hA) = C.normalSpace A hA ⊓ C.normalSpace B hB := by
  refine le_antisymm (le_inf (C.normalSpace_mono _ _ inf_le_left)
      (C.normalSpace_mono _ _ inf_le_right)) ?_
  rintro _ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hbits : C.displacementVector ⟨a.val, hA a.property⟩ =
      C.displacementVector ⟨b.val, hB b.property⟩ :=
    congrArg Multiplicative.ofAdd (ha.trans hb.symm)
  have he := congrArg Subtype.val (C.displacementVector_injective hbits)
  exact ⟨⟨a.val, a.property, he.symm ▸ b.property⟩, ha⟩

private theorem log_bound_of_orders {Q : Type} [Group Q] [Finite Q] {d z : ℕ}
    (hd : Nat.card (commutator Q) ≤ 2 ^ d) (hz : Nat.card (center Q) ≤ 2 ^ z)
    (hcost : 4 * d + 5 * z ≤ 32) (hzle : z ≤ 4) {e : ℝ} (he : e ≤ 5 / 4) :
    commutatorLog (⊤ : Subgroup Q) + e * centralizerLog (⊤ : Subgroup Q) ≤ 8 ∧
      centralizerLog (⊤ : Subgroup Q) ≤ 4 := by
  have hg := (commutatorLog_le_iff (⊤ : Subgroup Q) d).mpr
    (by simpa only [← commutator_def] using hd)
  have hc := (centralizerLog_le_iff (⊤ : Subgroup Q) z).mpr
    (by simpa only [coe_top, centralizer_univ] using hz)
  have hh : (4 : ℝ) * d + 5 * z ≤ 32 := by exact_mod_cast hcost
  have hz' : (z : ℝ) ≤ 4 := by exact_mod_cast hzle
  have he' := mul_le_mul_of_nonneg_right he (centralizerLog_nonneg (⊤ : Subgroup Q))
  exact ⟨by linarith, hc.trans hz'⟩

private theorem quotientLogBound_of_extraspecial_block_group_small {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 (Fin 8)) (hU : IsPGroup 2 U)
    (hE : C.blockPerm.range = ExtraspecialBlock.finBlock) (hrank : 6 ≤ Group.rank U)
    (N : Subgroup U) [N.Normal] (hQ : ¬ IsMulCommutative (U ⧸ N)) {e : ℝ} (he : e ≤ 5 / 4) :
    HasQuotientLogBound (U ⧸ N) e 8 4 := by
  let K := C.blockKernel
  let B := N ⊓ K
  let D := relativeBurnsideDenominator K
  let W := C.normalSpace K le_rfl
  let A := C.normalSpace B inf_le_right
  let R := binaryAugmentation ExtraspecialBlock.finBlock W
  let q := QuotientGroup.mk' N
  let Z := center (U ⧸ N)
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hD' : D ≤ commutator U := C.relativeBurnsideDenominator_ker_le_commutator
  obtain ⟨hgen, hsource, hderived⟩ := C.extraspecial_rank_six_card_profile hU hE hrank
  have hW : Nat.card W = 4 * Nat.card R := by
    have h := C.card_normalSpace_eq_pow_normalGen_mul_augmentation hU K le_rfl
    rwa [hgen, hE] at h
  have hWstable : BinaryPermutationGeneration.Stable ExtraspecialBlock.finBlock W :=
    hE ▸ C.normalSpace_stable K le_rfl
  have hAstable : BinaryPermutationGeneration.Stable ExtraspecialBlock.finBlock A :=
    hE ▸ C.normalSpace_stable B inf_le_right
  have hAW : A ≤ W := C.normalSpace_mono _ _ inf_le_right
  have hR : C.normalSpace D hDK = R := by
    change _ = binaryAugmentation ExtraspecialBlock.finBlock W
    rw [← hE]
    exact C.normalSpace_relativeDenominator_eq_augmentation K le_rfl
  have hInter : Nat.card (A ⊓ R : Submodule (ZMod 2) (Fin 8 → ZMod 2)) =
      Nat.card (N ⊓ D : Subgroup U) := by
    rw [← hR, ← C.normalSpace_inf inf_le_right hDK, C.card_normalSpace_eq]
    rw [inf_assoc, inf_eq_right.mpr hDK]
  have hDfact : Nat.card (commutator (U ⧸ N)) * Nat.card (N ⊓ commutator U : Subgroup U) =
      2 * Nat.card R := by
    have h := q.ker.relIndex_mul_card (commutator U)
    rw [Subgroup.relIndex_ker, map_commutator_of_surjective (QuotientGroup.mk'_surjective N),
      QuotientGroup.ker_mk', hderived] at h
    exact h
  have hprod : Nat.card (commutator (U ⧸ N)) * Nat.card (N ⊓ D : Subgroup U) ≤
      2 * Nat.card R := by
    rw [← hDfact]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le (inf_le_inf_left N hD'))
  have hAcard : Nat.card A = Nat.card B := C.card_normalSpace_eq _ _
  have hNcard : K.relIndex N * Nat.card A = Nat.card N := by
    rw [hAcard, show B = N ⊓ K from rfl, inf_comm]
    exact K.relIndex_mul_card N
  obtain ⟨d, z, hd, hz, hcost, hzle, hother⟩ := normalF_axis_envelope hWstable hAstable hAW hW
  have hd' : Nat.card (commutator (U ⧸ N)) ≤ 2 ^ d := by
    rw [hInter] at hd
    exact Nat.le_of_mul_le_mul_right (hprod.trans (hd.trans_eq (Nat.mul_comm _ _))) Nat.card_pos
  obtain ⟨hcenter, hcentral⟩ := C.normalF_center_axis_capacities hE N
  refine ⟨⊤, inferInstance, ?_⟩
  by_cases hN : N ≤ K
  · have hNA : Nat.card N = Nat.card A := by
      rw [hAcard, show B = N ⊓ K from rfl, inf_eq_left.mpr hN]
    have hz' : Nat.card Z ≤ 2 ^ z := by
      rw [hNA] at hcentral
      exact Nat.le_of_mul_le_mul_right ((hcentral hN).trans (hz.trans_eq (Nat.mul_comm _ _)))
        Nat.card_pos
    exact log_bound_of_orders hd' hz' hcost hzle he
  · have hidx : 2 ≤ K.relIndex N := by
      have hpos : K.relIndex N ≠ 0 := by
        intro hzero
        rw [hzero, zero_mul] at hNcard
        exact Nat.card_pos.ne' hNcard.symm
      have hne : K.relIndex N ≠ 1 := fun h => hN (Subgroup.relIndex_eq_one.mp h)
      omega
    have hlarge : 2 * Nat.card A ≤ Nat.card N := by
      rw [← hNcard]
      exact Nat.mul_le_mul_right _ hidx
    rcases hother with hRA | ⟨z', hz', hcost', hzle'⟩
    · have hDA : D ≤ B := C.le_of_normalSpace_le hDK inf_le_right (hR.symm ▸ hRA)
      have hDN : D ≤ N := hDA.trans inf_le_left
      have hRcard : Nat.card R = Nat.card D := by rw [← hR, C.card_normalSpace_eq]
      have hder : Nat.card (commutator (U ⧸ N)) ≤ 2 := by
        rw [inf_eq_right.mpr hDN, hRcard] at hprod
        exact Nat.le_of_mul_le_mul_right hprod Nat.card_pos
      have hcenterIndex : 4 * Nat.card Z ≤ Nat.card (U ⧸ N) := by
        rw [← Z.index_mul_card]
        exact Nat.mul_le_mul_right _ (four_le_index_center_of_not_isMulCommutative hQ)
      have htotal : Nat.card (U ⧸ N) * Nat.card N = 128 * Nat.card R := by
        rw [← hsource]
        exact N.index_mul_card
      have hRAcard : Nat.card R ≤ Nat.card A := Nat.card_le_card_of_injective (Submodule.inclusion hRA)
        (Submodule.inclusion_injective hRA)
      have hgroup : Nat.card (U ⧸ N) ≤ 64 := by
        apply Nat.le_of_mul_le_mul_right (c := 2 * Nat.card R) _ (Nat.mul_pos (by decide) Nat.card_pos)
        calc
          _ ≤ Nat.card (U ⧸ N) * Nat.card N :=
            Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hRAcard).trans hlarge)
          _ = _ := by rw [htotal]; ring
      have hZ : Nat.card Z ≤ 16 := by omega
      exact log_bound_of_orders (d := 1) (z := 4) hder hZ (by decide) (by decide) he
    · have hZ : Nat.card Z ≤ 2 ^ z' := by
        have h := (Nat.mul_le_mul_left (Nat.card Z) hlarge).trans (hcenter.trans hz')
        rw [Nat.mul_comm (Nat.card Z)] at h
        exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (by decide) Nat.card_pos)
      exact log_bound_of_orders hd' hZ hcost' hzle' he

/-- With an extraspecial block group and rank at least six, every
nonabelian quotient satisfies the logarithm bounds for any coefficient at most five quarters. -/
theorem quotientLogBound_of_extraspecial_block_group {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 (Fin 8)) (hU : IsPGroup 2 U)
    (hE : C.blockPerm.range = ExtraspecialBlock.finBlock) (hrank : 6 ≤ Group.rank U)
    (N : Subgroup U) [hN : N.Normal] (hQ : ¬ IsMulCommutative (U ⧸ N)) {e : ℝ} (he : e ≤ 5 / 4) :
    HasQuotientLogBound (U ⧸ N) e 8 4 := by
  let labels := C.coordinateEquiv.symm
  let P := U.map labels.permCongrHom.toMonoidHom
  let φ : U ≃* P := labels.permCongrHom.subgroupMap U
  have hact (u : U) (i : Fin 8) (a : ZMod 2) :
      (φ u).val (i, a) = (C.blockPerm u i, a + C.displacement u i) := by
    change labels (u.val (C.coordinateEquiv (i, a))) = _
    rw [C.apply_coordinateEquiv]
    exact C.coordinateEquiv.symm_apply_apply _
  let D : CyclicBlockCoordinates P 2 (Fin 8) :=
    { coordinateEquiv := Equiv.refl _
      exists_apply_coordinateEquiv := fun p hp => by
        obtain ⟨u, hu⟩ := φ.surjective ⟨p, hp⟩
        have hv : (φ u).val = p := congrArg Subtype.val hu
        exact ⟨C.blockPerm u, C.displacement u, fun i a => hv ▸ hact u i a⟩ }
  have hπ (u : U) : D.blockPerm (φ u) = C.blockPerm u := by
    apply Equiv.ext
    intro i
    exact (D.apply_coordinateEquiv_eq_iff.mp (hact u i 0)).1
  have hE' : D.blockPerm.range = ExtraspecialBlock.finBlock := by
    rw [← hE]
    ext p
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := φ.surjective v
      exact ⟨u, (hπ u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨φ u, hπ u⟩
  let M := N.map (φ : U →* P)
  let : M.Normal := hN.map _ φ.surjective
  let q := QuotientGroup.congr N M φ rfl
  have hQ' : ¬ IsMulCommutative (P ⧸ M) := by
    intro h
    exact hQ ⟨⟨fun a b => q.injective (by
      simpa only [map_mul] using h.is_comm.comm (q a) (q b))⟩⟩
  have hrank' := hrank.trans_eq (Group.rank_congr φ)
  exact HasQuotientLogBound.of_mulEquiv q.symm
    (D.quotientLogBound_of_extraspecial_block_group_small (hU.of_equiv φ) hE' hrank' M hQ' he)

end Erdos1162.CyclicBlockCoordinates
