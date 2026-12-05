module

public import Erdos1162.BinaryPairCanonicalLabels
public import Erdos1162.CyclicBlockCoordinateChange
public import Erdos1162.BinaryPairFrameSplitAction

/-!
# Affine flip groups on sixteen points

For `P ≤ S_8`, `affineFunctions P` consists of binary functions on the pairs whose differences under
`P` are constant. `affineFlipGroup P` consists of `(j,b) ↦ (p j,b+f j)` for `p ∈ P` and
`f ∈ affineFunctions P`, and has order `|P| · |affineFunctions P|`. If an eight-pair action has top
image `P`, every top element has a zero-displacement lift and the kernel displacement space equals
`affineFunctions P`, `map_octetPointLabels_eq_affineFlipGroup` identifies the relabelled action with
`affineFlipGroup P`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv CyclicBlockCoordinates

/-- Functions on the eight pairs with constant differences under each translation of `P`. -/
def affineFunctions (P : Subgroup (Perm (Fin 8))) : Submodule (ZMod 2) (Fin 8 → ZMod 2) where
  carrier := {f | ∀ p : P, ∀ j k, f (p.val j) + f j = f (p.val k) + f k}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro f g hf hg p j k
    simp only [Pi.add_apply, add_add_add_comm (f _) (g _) (f _) (g _), hf p j k, hg p j k]
  smul_mem' := by
    intro c f hf p j k
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hf p j k]

/-- A function is affine if its difference under each translation is independent of the pair. -/
theorem mem_affineFunctions {P : Subgroup (Perm (Fin 8))} {f : Fin 8 → ZMod 2} :
    f ∈ affineFunctions P ↔ ∀ p : P, ∀ j k, f (p.val j) + f j = f (p.val k) + f k :=
  Iff.rfl

private theorem comp_mem_affineFunctions {P : Subgroup (Perm (Fin 8))} {f : Fin 8 → ZMod 2}
    (hf : f ∈ affineFunctions P) (p : P) : f ∘ p.val ∈ affineFunctions P := by
  apply mem_affineFunctions.mpr
  intro q j k
  have h := mem_affineFunctions.mp hf (p * q * p⁻¹) (p.val j) (p.val k)
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply,
    Function.comp_apply] using h

/-- Assemble the permutation sending the point `(j, b)` to `(p j, b + f j)`,
in the numbering `j + 8 * b`. -/
def affinePairPermutation (p : Perm (Fin 8)) (f : Fin 8 → ZMod 2) : Perm (Fin 16) :=
  eightPairPointIndex.permCongr ((binaryFibreShift f).trans (p.prodCongr (Equiv.refl (ZMod 2))))

/-- Evaluate the assembled permutation on the point numbered `j + 8 * b`. -/
theorem affinePairPermutation_apply (p : Perm (Fin 8)) (f : Fin 8 → ZMod 2)
    (j : Fin 8) (b : ZMod 2) :
    affinePairPermutation p f (eightPairPointIndex (j, b)) = eightPairPointIndex (p j, b + f j) := by
  rw [affinePairPermutation, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
    binaryFibreShift_apply]
  rfl

private theorem affinePairPermutation_mul (p q : Perm (Fin 8)) (f g : Fin 8 → ZMod 2) :
    affinePairPermutation p f * affinePairPermutation q g =
      affinePairPermutation (p * q) (g + f ∘ q) := by
  ext x
  obtain ⟨⟨j, b⟩, rfl⟩ := eightPairPointIndex.surjective x
  simp only [Perm.mul_apply, affinePairPermutation_apply, add_assoc, Pi.add_apply,
    Function.comp_apply]

private theorem affinePairPermutation_one : affinePairPermutation 1 0 = 1 := by
  ext x
  obtain ⟨⟨j, b⟩, rfl⟩ := eightPairPointIndex.surjective x
  simp [affinePairPermutation_apply]

private theorem affinePairPermutation_injective {p q : Perm (Fin 8)} {f g : Fin 8 → ZMod 2}
    (h : affinePairPermutation p f = affinePairPermutation q g) : p = q ∧ f = g := by
  let fibre (j : Fin 8) : Set (Fin 16) := Set.range fun b : ZMod 2 => eightPairPointIndex (j, b)
  have himage (r : Perm (Fin 8)) (u : Fin 8 → ZMod 2) (j : Fin 8) :
      (affinePairPermutation r u) '' fibre j = fibre (r j) := by
    ext x
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b + u j, (affinePairPermutation_apply r u j b).symm⟩
    · rintro ⟨b, rfl⟩
      refine ⟨eightPairPointIndex (j, b - u j), ⟨_, rfl⟩, ?_⟩
      rw [affinePairPermutation_apply, sub_add_cancel]
  have hp : p = q := by
    apply Equiv.ext
    intro j
    have hsets : fibre (p j) = fibre (q j) := by
      rw [← himage p f j, ← himage q g j, h]
    have hmem : eightPairPointIndex (p j, 0) ∈ fibre (q j) := by
      rw [← hsets]
      exact ⟨0, rfl⟩
    obtain ⟨b, hb⟩ := hmem
    exact (congrArg Prod.fst (eightPairPointIndex.injective hb)).symm
  refine ⟨hp, ?_⟩
  subst q
  let e := p.prodCongr (Equiv.refl (ZMod 2))
  have hsplit : (binaryFibreShift f).trans e = (binaryFibreShift g).trans e :=
    eightPairPointIndex.permCongr.injective h
  have hshift : binaryFibreShift f = binaryFibreShift g :=
    Equiv.ext fun x => e.injective (Equiv.congr_fun hsplit x)
  funext j
  have hbit : 1 + f j = 1 + g j := congrArg Prod.snd (Equiv.congr_fun hshift (j, 1))
  exact add_left_cancel hbit

/-- The affine flip group on sixteen labels, with pair permutations in `P`
and displacement functions in `affineFunctions P`. -/
def affineFlipGroup (P : Subgroup (Perm (Fin 8))) : Subgroup (Perm (Fin 16)) where
  carrier := {s | ∃ p : P, ∃ f ∈ affineFunctions P, affinePairPermutation p.val f = s}
  one_mem' := by
    exact ⟨1, 0, (affineFunctions P).zero_mem, affinePairPermutation_one⟩
  mul_mem' := by
    rintro _ _ ⟨p, f, hf, rfl⟩ ⟨q, g, hg, rfl⟩
    exact ⟨p * q, g + f ∘ q.val, (affineFunctions P).add_mem hg (comp_mem_affineFunctions hf q),
      (affinePairPermutation_mul p.val q.val f g).symm⟩
  inv_mem' := by
    rintro _ ⟨p, f, hf, rfl⟩
    refine ⟨p⁻¹, f ∘ p.val.symm, comp_mem_affineFunctions hf p⁻¹, ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [affinePairPermutation_mul, Subgroup.coe_inv, inv_mul_cancel]
    have hzero : f + (f ∘ p.val.symm) ∘ p.val = 0 := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, Function.comp_apply, Equiv.symm_apply_apply,
        CharTwo.add_self_eq_zero]
    rw [hzero, affinePairPermutation_one]

/-- An element of the affine flip group has a translation of the pairs and an affine displacement. -/
theorem mem_affineFlipGroup {P : Subgroup (Perm (Fin 8))} {s : Perm (Fin 16)} :
    s ∈ affineFlipGroup P ↔ ∃ p ∈ P, ∃ f ∈ affineFunctions P, affinePairPermutation p f = s := by
  exact ⟨fun ⟨p, f, hf, he⟩ => ⟨p.val, p.property, f, hf, he⟩,
    fun ⟨p, hp, f, hf, he⟩ => ⟨⟨p, hp⟩, f, hf, he⟩⟩

/-- The order of an affine flip group is the order of the translation group times the
number of affine functions. -/
theorem card_affineFlipGroup_eq (P : Subgroup (Perm (Fin 8))) :
    Nat.card (affineFlipGroup P) = Nat.card P * Nat.card (affineFunctions P) := by
  rw [← Nat.card_prod]
  let f (x : P × affineFunctions P) : affineFlipGroup P :=
    ⟨affinePairPermutation x.1.val x.2.val, x.1, x.2.val, x.2.property, rfl⟩
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨hp, hf⟩ := affinePairPermutation_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext hp) (Subtype.ext hf)
  have hs : Function.Surjective f := by
    rintro ⟨s, p, g, hg, rfl⟩
    exact ⟨(p, ⟨g, hg⟩), rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩).symm

namespace CyclicBlockCoordinates

variable {I X : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

/-- Relabelling an eight-pair action by the numbers `j + 8 * b` carries each permutation
to the affine pair permutation with its block permutation and displacement. -/
theorem permCongr_octetPointLabels_eq_affinePairPermutation (t : T) :
    E.octetPointLabels.permCongr t.val = affinePairPermutation (E.blockPerm t) (E.displacement t) := by
  ext x
  obtain ⟨⟨j, b⟩, rfl⟩ := eightPairPointIndex.surjective x
  rw [Equiv.permCongr_apply, E.octetPointLabels_symm_eightPairPointIndex,
    E.apply_coordinateEquiv, E.octetPointLabels_frame, affinePairPermutation_apply]

/-- An eight-pair action with zero-displacement lifts and the full affine displacement
space becomes the affine flip group in pair-number order. -/
theorem map_octetPointLabels_eq_affineFlipGroup {P : Subgroup (Perm (Fin 8))}
    (hzero : ∀ p ∈ E.blockPerm.range, ∃ t : T, E.blockPerm t = p ∧ E.displacement t = 0)
    (htop : E.blockPerm.range = P)
    (hdisp : E.displacementSubmodule E.blockKernel le_rfl = affineFunctions P) :
    T.map E.octetPointLabels.permCongrHom.toMonoidHom = affineFlipGroup P := by
  have hsplit : E.zeroLiftTop = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨t, ht, ht0⟩ := hzero p.val p.property
    exact ⟨t, Subtype.ext ht, ht0⟩
  have hspace : E.normalSpace E.blockKernel le_rfl = affineFunctions P := by
    rw [← hdisp]
    ext f
    exact ⟨fun ⟨k, hk⟩ => ⟨k.val, k.property, hk⟩, fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he⟩⟩
  ext s
  rw [mem_affineFlipGroup]
  constructor
  · rintro ⟨t, ht, rfl⟩
    let u : T := ⟨t, ht⟩
    change ∃ p ∈ P, ∃ f ∈ affineFunctions P,
      affinePairPermutation p f = E.octetPointLabels.permCongr t
    have hu : E.affinePerm (E.blockPerm u) (E.displacement u) ∈ T := by
      rw [E.affinePerm_blockPerm_displacement]
      exact ht
    obtain ⟨hp, hf⟩ := (E.affinePerm_mem_iff_of_zeroLiftTop hsplit _ _).mp hu
    exact ⟨E.blockPerm u, htop ▸ hp, E.displacement u, hspace ▸ hf,
      (E.permCongr_octetPointLabels_eq_affinePairPermutation u).symm⟩
  · rintro ⟨p, hp, f, hf, rfl⟩
    obtain ⟨t, ht, ht'⟩ := E.exists_with_top_offset_of_zeroLiftTop hsplit p (htop.symm ▸ hp) f
      (hspace.symm ▸ hf)
    refine ⟨t.val, t.property, ?_⟩
    change E.octetPointLabels.permCongr t.val = _
    rw [E.permCongr_octetPointLabels_eq_affinePairPermutation, ht, ht']

/-- Renumbering outer blocks by the eight-pair coordinates gives the affine flip block group. -/
theorem reindex_octetPointLabels_range_eq_affineFlipGroup
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
    {P : Subgroup (Perm (Fin 8))}
    (houter : F.blockPerm.range = T)
    (hzero : ∀ p ∈ E.blockPerm.range, ∃ t : T, E.blockPerm t = p ∧ E.displacement t = 0)
    (htop : E.blockPerm.range = P)
    (hdisp : E.displacementSubmodule E.blockKernel le_rfl = affineFunctions P) :
    (F.reindex E.octetPointLabels).blockPerm.range = affineFlipGroup P := by
  rw [F.reindex_range_blockPerm, houter, E.map_octetPointLabels_eq_affineFlipGroup hzero htop hdisp]

end CyclicBlockCoordinates

end Erdos1162
