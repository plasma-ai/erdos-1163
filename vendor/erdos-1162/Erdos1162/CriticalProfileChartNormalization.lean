module

public import Erdos1162.CriticalProfileProduct
import Erdos1162.NormalizerMap

/-!
# Normalization of critical profile point charts

`profileProductChartHom` lets the profile action product act on an arbitrary labelled chart of
`2R + ε` points. `exists_normalized_profileProductChart` shows that for every subgroup `J` with full
block projections there are a layout `l` and a subgroup `K` with full block projections whose
realization on `l` is the image of `J` under the chart, obtained by reindexing the product with
local normalizer elements.
-/

@[expose] public section

open Equiv

namespace Erdos1162

variable {R : ℕ} {ε : Bool}

/-- Independent profile-block actions on an arbitrary labelled point chart. -/
noncomputable def profileProductChartHom (p : ↥(profileFiber R ε))
    (label : (Σ i : ProfileBlock ε p.val, Fin (profileOrbitDegree i.1)) ≃
      Fin (2 * R + ε.toNat)) : ProfileActionProduct p →* Perm (Fin (2 * R + ε.toNat)) :=
  (labelledPermHom label).comp
    (blockMap (fun i : ProfileBlock ε p.val => (profileBlock i.1).group.subtype))

private def profileChartFlatten (p : ↥(profileFiber R ε)) :
    (Σ i : ProfileBlock ε p.val, Fin (profileOrbitDegree i.1)) ≃
      OrbitPositions (profileMultiplicity ε p.val) profileOrbitDegree :=
  ⟨fun ⟨⟨i, j⟩, x⟩ => ⟨i, j, x⟩, fun ⟨i, j, x⟩ => ⟨⟨i, j⟩, x⟩,
    fun _ => rfl, fun _ => rfl⟩

private noncomputable def profileNormalizerConjugation
    (i : Fin 6) (a : profileOrbitNormalizer i) :
    (profileBlock i).group ≃* (profileBlock i).group := by
  have ha : a.val ∈ Subgroup.normalizer ((profileBlock i).group : Set _) := by
    rw [(profileBlock i).normalizer_eq]
    exact a.property
  have he := (mem_normalizer_iff_map_conj (profileBlock i).group a.val).mp ha
  exact ((MulAut.conj a.val).subgroupMap (profileBlock i).group).trans (MulEquiv.subgroupCongr he)

private theorem profileNormalizerConjugation_action (i : Fin 6) (a : profileOrbitNormalizer i)
    (g : (profileBlock i).group) (x : Fin (profileOrbitDegree i)) :
    (profileNormalizerConjugation i a g).val (a.val x) = a.val (g.val x) := by
  change (a.val * g.val * a.val⁻¹) (a.val x) = _
  change a.val (g.val (a.val.symm (a.val x))) = _
  rw [a.val.symm_apply_apply]

private noncomputable def reindexProfileProduct (p : ↥(profileFiber R ε))
    (c : OrbitBlockChanges (profileMultiplicity ε p.val) profileOrbitDegree profileOrbitNormalizer) :
    ProfileActionProduct p →* ProfileActionProduct p where
  toFun g b :=
    let j := (c b.1).1.symm b.2
    profileNormalizerConjugation b.1 ((c b.1).2 j) (g ⟨b.1, j⟩)
  map_one' := by
    funext b
    exact (profileNormalizerConjugation _ _).map_one
  map_mul' g h := by
    funext b
    exact (profileNormalizerConjugation _ _).map_mul _ _

private theorem reindexProfileProduct_apply_copy (p : ↥(profileFiber R ε))
    (c : OrbitBlockChanges (profileMultiplicity ε p.val) profileOrbitDegree profileOrbitNormalizer)
    (g : ProfileActionProduct p) (i : Fin 6) (j : Fin (profileMultiplicity ε p.val i)) :
    reindexProfileProduct p c g ⟨i, (c i).1 j⟩ =
      profileNormalizerConjugation i ((c i).2 j) (g ⟨i, j⟩) := by
  change profileNormalizerConjugation i ((c i).2 ((c i).1.symm ((c i).1 j)))
    (g ⟨i, (c i).1.symm ((c i).1 j)⟩) = _
  rw [(c i).1.symm_apply_apply]

private theorem hasFullProfileProductProjections_reindex (p : ↥(profileFiber R ε))
    (c : OrbitBlockChanges (profileMultiplicity ε p.val) profileOrbitDegree profileOrbitNormalizer)
    (J : Subgroup (ProfileActionProduct p)) (hJ : HasFullProfileProductProjections p J) :
    HasFullProfileProductProjections p (J.map (reindexProfileProduct p c)) := by
  rintro ⟨i, j⟩ g
  let j₀ := (c i).1.symm j
  let a := profileNormalizerConjugation i ((c i).2 j₀)
  obtain ⟨y, hy⟩ := hJ ⟨i, j₀⟩ (a.symm g)
  refine ⟨⟨reindexProfileProduct p c y.val, ⟨y.val, y.property, rfl⟩⟩, ?_⟩
  change a (y.val ⟨i, j₀⟩) = g
  change y.val ⟨i, j₀⟩ = a.symm g at hy
  rw [hy, a.apply_symm_apply]

/-- Normalizing a point chart to the representative of its layout preserves
the actual subgroup and full local projections. -/
theorem exists_normalized_profileProductChart (p : ↥(profileFiber R ε))
    (label : (Σ i : ProfileBlock ε p.val, Fin (profileOrbitDegree i.1)) ≃
      Fin (2 * R + ε.toNat))
    (J : Subgroup (ProfileActionProduct p)) (hJ : HasFullProfileProductProjections p J) :
    ∃ (l : ProfileLayout ε p.val) (K : Subgroup (ProfileActionProduct p)),
      HasFullProfileProductProjections p K ∧
        profileProductRealization p l K = J.map (profileProductChartHom p label) := by
  let a : Perm (OrbitPositions (profileMultiplicity ε p.val) profileOrbitDegree) :=
    ((profileChartFlatten p).symm.trans label).trans (profilePositionsLabel p).symm
  let l : ProfileLayout ε p.val := QuotientGroup.mk a
  have hl : (l.out : ProfileLayout ε p.val) = a := l.out_eq
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hl
  have ha : l.out * reindexBlocks (profileMultiplicity ε p.val) profileOrbitDegree
      profileOrbitNormalizer c = a := by
    rw [hc, mul_inv_cancel_left]
  have hpoint (i : Fin 6) (j : Fin (profileMultiplicity ε p.val i))
      (x : Fin (profileOrbitDegree i)) :
      label ⟨⟨i, j⟩, x⟩ =
        profilePointLabel p l ⟨⟨i, (c i).1 j⟩, ((c i).2 j).val x⟩ := by
    have h := congrArg
      (fun b : Perm (OrbitPositions (profileMultiplicity ε p.val) profileOrbitDegree) =>
        profilePositionsLabel p (b ⟨i, j, x⟩)) ha
    change profilePointLabel p l ⟨⟨i, (c i).1 j⟩, ((c i).2 j).val x⟩ =
      profilePositionsLabel p ((profilePositionsLabel p).symm (label ⟨⟨i, j⟩, x⟩)) at h
    rw [(profilePositionsLabel p).apply_symm_apply] at h
    exact h.symm
  have hintertwine :
      (profileProductChartHom p (profilePointLabel p l)).comp (reindexProfileProduct p c) =
        profileProductChartHom p label := by
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro z
    obtain ⟨⟨⟨i, j⟩, x⟩, rfl⟩ := label.surjective z
    change labelledPermHom (profilePointLabel p l)
      (blockMap (fun b : ProfileBlock ε p.val => (profileBlock b.1).group.subtype)
        (reindexProfileProduct p c g)) (label ⟨⟨i, j⟩, x⟩) =
      labelledPermHom label
        (blockMap (fun b : ProfileBlock ε p.val => (profileBlock b.1).group.subtype) g)
        (label ⟨⟨i, j⟩, x⟩)
    rw [labelledPermHom_apply_block, hpoint i j x, labelledPermHom_apply_block]
    change profilePointLabel p l ⟨⟨i, (c i).1 j⟩,
      (reindexProfileProduct p c g ⟨i, (c i).1 j⟩).val (((c i).2 j).val x)⟩ =
      label ⟨⟨i, j⟩, (g ⟨i, j⟩).val x⟩
    rw [reindexProfileProduct_apply_copy, profileNormalizerConjugation_action, hpoint]
  refine ⟨l, J.map (reindexProfileProduct p c),
    hasFullProfileProductProjections_reindex p c J hJ, ?_⟩
  change (J.map (reindexProfileProduct p c)).map
      (profileProductChartHom p (profilePointLabel p l)) = J.map (profileProductChartHom p label)
  rw [Subgroup.map_map, hintertwine]

end Erdos1162
