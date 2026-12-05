module

public import Erdos1162.DegreeSixteenNormalSubgroups
public import Erdos1162.RelativeBurnsideExact
public import Erdos1162.BlockKernelNormalGeneration
import Erdos1162.RelativeBurnsideSaturation
import Mathlib.Tactic

/-!
# Saturation of normal generation over sixteen blocks

With a nontrivial square in the block group, a proper normal subgroup needing at least
nine normal generators at ambient rank at most nine has proper image. The image and
the kernel intersection must both attain their respective generation bounds.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

private theorem normalGeneration_saturation_of_rank_le_nine_fin
    {n : ℕ} {U : Subgroup (Perm (Fin n))} (C : CyclicBlockCoordinates U 2 (Fin 16))
    (hU : IsPGroup 2 U) (htrans : IsPretransitive C.blockPerm.range (Fin 16))
    (hsq : ¬ ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hrank : Group.rank U ≤ 9) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hnine : 9 ≤ normalGenerationNumber N) :
    N.map C.blockPerm.rangeRestrict ≠ ⊤ ∧
      normalGenerationNumber (N.map C.blockPerm.rangeRestrict) = 5 ∧
      (N.map C.blockPerm.rangeRestrict).index = 2 ∧
      6 ≤ Group.rank C.blockPerm.range ∧
      normalGenerationNumber (N ⊓ C.blockKernel) = 4 ∧
      relativeBurnsideDenominator (N ⊓ C.blockKernel) =
        relativeBurnsideDenominator N ⊓ (N ⊓ C.blockKernel) ∧
      ⁅C.blockKernel, N⁆ ≤ relativeBurnsideDenominator (N ⊓ C.blockKernel) := by
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  have hf : Function.Surjective f := C.blockPerm.rangeRestrict_surjective
  have hK : f.ker = C.blockKernel := MonoidHom.ker_rangeRestrict _
  have hI := Nat.card_fin 16
  let : P.Normal := Subgroup.Normal.map inferInstance _ hf
  have hB := hU.of_surjective f hf
  have hP : P ≠ ⊤ := by
    intro hfull
    let : Group.IsNilpotent U := hU.isNilpotent
    have h := C.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hproper
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  have himage := normalGenerationNumber_le_five_of_card_eq_sixteen hB htrans hI P hP
  have hker : normalGenerationNumber (N ⊓ f.ker) ≤ 4 := by
    have h := C.normalGenerationNumber_le_card_div_four (N := N ⊓ C.blockKernel) hU htrans hsq
      inf_le_right
    rw [hK]
    simpa only [hI] using h
  obtain ⟨hfour, hfive, hDen, hComm⟩ :=
    relativeBurnside_saturation_of_intersection_image f hf hU N 4 5 hnine hker himage
  have hindex :=
    index_eq_two_of_five_le_normalGenerationNumber_of_card_eq_sixteen hB htrans hI P hP hfive.ge
  have hsix :=
    six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen hB htrans hI P hP hfive.ge
  rw [hK] at hfour hDen hComm
  exact ⟨hP, hfive, hindex, hsix, hfour, hDen, hComm⟩

private noncomputable def numberPoints {X I : Type*} {U : Subgroup (Perm X)}
    (C : CyclicBlockCoordinates U 2 I) {n : ℕ} (e : X ≃ Fin n) :
    CyclicBlockCoordinates (numberedGroup U e) 2 I where
  coordinateEquiv := C.coordinateEquiv.trans e
  exists_apply_coordinateEquiv g hg := by
    obtain ⟨u, hu⟩ := (numberedGroupEquiv U e).surjective ⟨g, hg⟩
    refine ⟨C.blockPerm u, C.displacement u, fun i a => ?_⟩
    change g (e (C.coordinateEquiv (i, a))) =
      e (C.coordinateEquiv (C.blockPerm u i, a + C.displacement u i))
    have hgu : (numberedGroupEquiv U e u : Perm (Fin n)) = g := congrArg Subtype.val hu
    rw [← hgu, coe_numberedGroupEquiv_apply, numberedPermHom_apply]
    exact congrArg e (C.apply_coordinateEquiv u i a)

private theorem numberPoints_blockPerm {X I : Type*} {U : Subgroup (Perm X)}
    (C : CyclicBlockCoordinates U 2 I) {n : ℕ} (e : X ≃ Fin n) (u : U) :
    (C.numberPoints e).blockPerm (numberedGroupEquiv U e u) = C.blockPerm u := by
  apply Equiv.ext
  intro i
  exact (((C.numberPoints e).apply_coordinateEquiv_eq_iff
    (u := numberedGroupEquiv U e u) (i := i) (j := C.blockPerm u i) (a := 0)
    (b := C.displacement u i)).mp (by
      change (numberedGroupEquiv U e u : Perm (Fin n)) (e (C.coordinateEquiv (i, 0))) =
        e (C.coordinateEquiv (C.blockPerm u i, C.displacement u i))
      rw [coe_numberedGroupEquiv_apply, numberedPermHom_apply]
      change e ((u : Perm X) (C.coordinateEquiv (i, 0))) = _
      rw [C.apply_coordinateEquiv, zero_add])).1

/-- With sixteen blocks and a nontrivial square in the transitive block group, a proper normal
subgroup needing at least nine ambient normal generators at rank at most nine has an index-two
image needing five normal generators in a block group of rank at least six. The intersection with the block
kernel needs four ambient normal generators. Its relative Frattini subgroup is the corresponding
intersection with the relative Frattini subgroup of the given normal subgroup and contains the
commutator of the block kernel with the given normal subgroup. -/
theorem normalGeneration_saturation_of_rank_le_nine
    {X I : Type*} [Finite X] [Finite I] {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I)
    (hU : IsPGroup 2 U) (htrans : IsPretransitive C.blockPerm.range I)
    (hsq : ¬ ∀ u : U, C.blockPerm u ^ 2 = 1) (hI : Nat.card I = 16)
    (hrank : Group.rank U ≤ 9) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hnine : 9 ≤ normalGenerationNumber N) :
    N.map C.blockPerm.rangeRestrict ≠ ⊤ ∧
      normalGenerationNumber (N.map C.blockPerm.rangeRestrict) = 5 ∧
      (N.map C.blockPerm.rangeRestrict).index = 2 ∧
      6 ≤ Group.rank C.blockPerm.range ∧
      normalGenerationNumber (N ⊓ C.blockKernel) = 4 ∧
      relativeBurnsideDenominator (N ⊓ C.blockKernel) =
        relativeBurnsideDenominator N ⊓ (N ⊓ C.blockKernel) ∧
      ⁅C.blockKernel, N⁆ ≤ relativeBurnsideDenominator (N ⊓ C.blockKernel) := by
  let e := Finite.equivFin X
  let b := Finite.equivFinOfCardEq hI
  let φ := numberedGroupEquiv U e
  let D := (C.reindex b).numberPoints e
  let M := N.map φ.toMonoidHom
  let : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hM : M ≠ ⊤ := by
    intro h
    exact hproper (φ.mapSubgroup.injective (h.trans (Subgroup.map_equiv_top φ).symm))
  have hπ (u : U) : D.blockPerm (φ u) = b.permCongr (C.blockPerm u) :=
    ((C.reindex b).numberPoints_blockPerm e u).trans (C.reindex_blockPerm b u)
  have hD : IsPretransitive D.blockPerm.range (Fin 16) := by
    apply D.isPretransitive_range_blockPerm_iff.mpr
    intro i j
    obtain ⟨u, hu⟩ := C.isPretransitive_range_blockPerm_iff.mp htrans (b.symm i) (b.symm j)
    exact ⟨φ u, by rw [hπ, Equiv.permCongr_apply, hu, b.apply_symm_apply]⟩
  have hsq' : ¬ ∀ v : numberedGroup U e, D.blockPerm v ^ 2 = 1 := by
    intro h
    apply hsq
    intro u
    have hu := h (φ u)
    rw [hπ] at hu
    exact b.permCongrHom.injective (by rw [map_pow, map_one]; exact hu)
  have hrank' : Group.rank (numberedGroup U e) ≤ 9 := (Group.rank_congr φ) ▸ hrank
  have hnine' : 9 ≤ normalGenerationNumber M := (normalGenerationNumber_map_equiv φ N).symm ▸ hnine
  obtain ⟨hproper', hfive, hindex, hsix, hfour, hDen, hComm⟩ :=
    D.normalGeneration_saturation_of_rank_le_nine_fin (hU.of_equiv φ) hD hsq' hrank' M hM hnine'

  -- Transport the block image along the induced isomorphism of block groups.
  have hRange : D.blockPerm.range = C.blockPerm.range.map b.permCongrHom.toMonoidHom := by
    ext p
    change (∃ v, D.blockPerm v = p) ↔
      ∃ q, (∃ u, C.blockPerm u = q) ∧ b.permCongr q = p
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := φ.surjective v
      exact ⟨_, ⟨u, rfl⟩, (hπ u).symm⟩
    · rintro ⟨q, ⟨u, rfl⟩, rfl⟩
      exact ⟨φ u, hπ u⟩
  let ψ : C.blockPerm.range ≃* D.blockPerm.range :=
    (b.permCongrHom.subgroupMap _).trans (MulEquiv.subgroupCongr hRange.symm)
  have hcomp : D.blockPerm.rangeRestrict.comp φ.toMonoidHom =
      ψ.toMonoidHom.comp C.blockPerm.rangeRestrict := by
    ext u : 1
    exact Subtype.ext (hπ u)
  have hP : (N.map C.blockPerm.rangeRestrict).map ψ.toMonoidHom = M.map D.blockPerm.rangeRestrict := by
    rw [Subgroup.map_map, show M = N.map φ.toMonoidHom from rfl, Subgroup.map_map, hcomp]

  -- Transport the kernel intersection, its denominator, and the commutator.
  have hK : C.blockKernel.map φ.toMonoidHom = D.blockKernel := by
    ext v
    obtain ⟨u, rfl⟩ := φ.surjective v
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    change C.blockPerm u = 1 ↔ D.blockPerm (φ u) = 1
    rw [hπ]
    exact (map_eq_one_iff b.permCongrHom b.permCongrHom.injective).symm
  have hB : (N ⊓ C.blockKernel).map φ.toMonoidHom = M ⊓ D.blockKernel := by
    rw [Subgroup.map_inf _ _ φ.toMonoidHom φ.injective, hK]
  refine ⟨?_, ?_, ?_, (Group.rank_congr ψ).symm ▸ hsix, ?_, ?_, ?_⟩
  · intro h
    apply hproper'
    rw [← hP, h]
    exact Subgroup.map_top_of_surjective ψ.toMonoidHom ψ.surjective
  · exact (normalGenerationNumber_map_equiv ψ _).symm.trans (hP.symm ▸ hfive)
  · exact (Subgroup.index_map_equiv _ ψ).symm.trans (hP.symm ▸ hindex)
  · exact (normalGenerationNumber_map_equiv φ _).symm.trans (hB.symm ▸ hfour)
  · apply Subgroup.map_injective (f := φ.toMonoidHom) φ.injective
    rw [map_relativeBurnsideDenominator_of_surjective φ.toMonoidHom φ.surjective,
      Subgroup.map_inf (relativeBurnsideDenominator N) (N ⊓ C.blockKernel)
        φ.toMonoidHom φ.injective,
      map_relativeBurnsideDenominator_of_surjective φ.toMonoidHom φ.surjective, hB]
    exact hDen
  · apply (Subgroup.map_le_map_iff_of_injective (f := φ.toMonoidHom) φ.injective).mp
    rw [Subgroup.map_commutator, hK,
      map_relativeBurnsideDenominator_of_surjective φ.toMonoidHom φ.surjective, hB]
    exact hComm

end Erdos1162.CyclicBlockCoordinates
