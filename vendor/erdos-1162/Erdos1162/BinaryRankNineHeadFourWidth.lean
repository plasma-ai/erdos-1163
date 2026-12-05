module

public import Erdos1162.BinaryFourAntichainShearWidths
public import Erdos1162.BinaryPairTriangularWidth
public import Erdos1162.BinarySingletonTerminal

/-!
# Width seven over a nonelementary top from a kernel normal subgroup

Let a 2-group `U` act on `X` with pair coordinates on sixteen blocks and a transitive, nonelementary
top. If some subgroup normal in `U` and contained in the pair kernel needs at least four ambient
normal generators, every `U`-stable subspace of `X → ZMod 2` is spanned by the `U`-translates of at
most seven vectors (`generated_le_seven_of_nonelementary_sixteen_kernel_rank_four`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth
open BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- A rank-four normal subgroup in the actual pair kernel gives width
seven when the literal degree-sixteen top is nonelementary. -/
theorem generated_le_seven_of_nonelementary_sixteen_kernel_rank_four
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Equiv.Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [MulAction.IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hnon : ¬∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) (hRank : 4 ≤ normalGenerationNumber N)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) :
    Generated U M 7 := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  have hTop := hU.of_surjective _ F.blockPerm.rangeRestrict_surjective
  obtain ⟨T⟩ := nonempty_triangularCoordinates (n := 4) h16 inferInstance hTop
  let e := T.labelEquiv
  let W := F.normalSpace N hN
  let C := ungradedCoordinates e
  let s := attainableLabels C W
  let L := maximalMasks s
  have hW : Stable U W := F.binary_normalSpace_stable N hN
  have hstep (v : I → ZMod 2) (a b : Fin 16) (hab : digitSet b ⊆ digitSet a)
      (hv : IsLeadingCoordinate C v a) : ∃ w ∈ translateSpan U v, IsLeadingCoordinate C w b :=
    exists_leading_translate_of_single_deletions e (F.exists_hasLeading_ungraded_shift_sub_removeIndex T)
      v a b hab hv
  have hspan (v : W) : translateSpan U v.val ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact hW u _ v.property
  have hgen : Generated U W L.card :=
    generated_of_maximal_boolean_masks_of_lowering e W hW (fun v _ a b hab hv => hstep v a b hab hv)
  have hLc : 4 ≤ L.card := hRank.trans (F.normalGen_le_of_binary_generated N hN _ hgen)
  have hsub : L ⊆ s := fun _ ha => (Finset.mem_filter.mp ha).1
  have hanti : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (L : Set (Fin 16)) := by
    intro a ha b hb hne hab
    have h := (Finset.mem_filter.mp (show a ∈ maximalMasks s from ha)).2
    exact hne (h b (hsub hb) hab).symm
  have hdown (a b : Fin 16) (hab : digitSet b ⊆ digitSet a) (ha : a ∈ s) : b ∈ s := by
    obtain ⟨v, hv⟩ := (mem_attainableLabels C W a).mp ha
    obtain ⟨w, hw, hwlead⟩ := hstep v.val a b hab hv
    exact (mem_attainableLabels C W b).mpr ⟨⟨w, hspan v hw⟩, hwlead⟩
  have hshear (b : Fin 16) (hb : b ∈ s) :
      ∃ u : F.blockKernel, IsLeadingPosition (ungradedCoordinates e (F.displacement u)) b := by
    obtain ⟨v, hv⟩ := (mem_attainableLabels C W b).mp hb
    have hvW : ∃ n : N, F.displacement (⟨n.val, hN n.property⟩ : F.blockKernel) = v.val := v.property
    obtain ⟨n, hn⟩ := hvW
    exact ⟨⟨n.val, hN n.property⟩, hn.symm ▸ hv⟩
  rcases BinaryFourAntichainShearWidths.exists_ordered_shear_chains_of_four_le_card (fun a => a ∈ s)
    hdown L hanti hLc (fun _ ha => hsub ha) with hsingle | ⟨Allowed, hAllowed, chain, hchain⟩
  · exfalso
    apply hnon
    have hsmall (a : Fin 16) (ha : a ∈ s) : (digitSet a).card ≤ 1 := by
      obtain ⟨b, hb, hab⟩ := exists_maximal_mask_above s ha
      exact (Finset.card_le_card hab).trans_eq (hsingle b hb)
    have hsquare := F.squares_act_trivially_of_singleton_kernel_masks hU e N hN hRank hsmall
    intro u
    exact congrArg Subtype.val (hsquare (F.blockPerm.rangeRestrict u))
  · exact F.generated_of_triangular_leading_shears T Allowed chain hchain
      (fun b hb => hshear b (hAllowed b hb)) M hM

/-- info: 'Erdos1162.CyclicBlockCoordinates.generated_le_seven_of_nonelementary_sixteen_kernel_rank_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generated_le_seven_of_nonelementary_sixteen_kernel_rank_four

end Erdos1162.CyclicBlockCoordinates
