module

public import Erdos1162.BinaryCriticalPairWidth
public import Erdos1162.ShearDeletionWidth

/-!
# Width six from a kernel normal subgroup and the extra top shear

Let `U` act on `X` with pair coordinates on sixteen Boolean block labels, and suppose the four pure
translations and the extra top shear lift to `U`. If a subgroup normal in `U` and contained in the
pair kernel needs at least four ambient normal generators, every `U`-stable subspace of `X → ZMod 2`
is spanned by the `U`-translates of at most six vectors
(`generated_le_six_of_rank_four_common_top`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm
open BinaryHeadThreeTopPaths (HeadRaises topWeight topRel_refl topRel_trans topRel_weight_lt)
open BinaryHeadFourChainCertificate
open BinaryMaximalLeadingWidth BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- Four pure top translations and the extra top shear give width six
when an actual normal subgroup in the pair kernel has normal rank four. -/
theorem generated_le_six_of_rank_four_common_top
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hextra : ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    [Fact (Nat.Prime 2)]
    (K : Subgroup U) [K.Normal] (hK : K ≤ F.blockKernel) (hRank : 4 ≤ normalGenerationNumber K)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  classical
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let N := F.normalSpace K hK
  let C := ungradedCoordinates e
  let A := attainableLabels C N
  let Covers (s : Finset (Fin 16)) := ∀ a ∈ A, ∃ b ∈ s, HeadRaises b a
  have hexists : ∃ n : ℕ, ∃ s : Finset (Fin 16), s ⊆ A ∧ s.card = n ∧ Covers s :=
    ⟨A.card, A, fun _ ha => ha, rfl, fun a ha => ⟨a, ha, topRel_refl a⟩⟩
  obtain ⟨s, hs, hsize, hcover⟩ := Nat.find_spec hexists
  -- A label reached from another chosen label is redundant.
  have hanti : IsAntichain HeadRaises (s : Set (Fin 16)) := by
    intro a ha b hb hne hab
    have herase : Covers (s.erase b) := by
      intro c hc
      obtain ⟨d, hd, hdc⟩ := hcover c hc
      rcases eq_or_ne d b with rfl | hdb
      · exact ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩, topRel_trans _ _ _ hab hdc⟩
      · exact ⟨d, Finset.mem_erase.mpr ⟨hdb, hd⟩, hdc⟩
    have hmin : Nat.find hexists ≤ (s.erase b).card :=
      Nat.find_min' hexists ⟨s.erase b, (Finset.erase_subset _ _).trans hs, rfl, herase⟩
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem hb)) (hsize.trans_le hmin)
  have hgen : Generated U N s.card := by
    let index : Fin s.card ≃ ↥s := s.equivFin.symm
    have hseed (j : Fin s.card) : ∃ v : N, IsLeadingCoordinate C v.val (index j).val :=
      (mem_attainableLabels C N _).mp (hs (index j).property)
    let seed (j : Fin s.card) : N := (hseed j).choose
    apply generated_of_leading_seeds U N (F.binary_normalSpace_stable K hK) C
      (ungradedCoordinates_injective e) seed
    intro v hv a ha
    obtain ⟨b, hb, hba⟩ := hcover a ((mem_attainableLabels C N a).mpr ⟨⟨v, hv⟩, ha⟩)
    obtain ⟨j, hj⟩ := index.surjective ⟨b, hb⟩
    have hlead : IsLeadingCoordinate C (seed j).val (index j).val := (hseed j).choose_spec
    rw [hj] at hlead
    exact ⟨j, F.exists_leading_translate_of_headRaises e htranslations hextra (seed j).val hba hlead⟩
  have hcard : 4 ≤ s.card := hRank.trans (F.normalGen_le_of_binary_generated K hK s.card hgen)
  obtain ⟨c, hc⟩ := antichain_contains_labels s hanti hcard
  have hlift (j : Fin 4) : ∃ u : F.blockKernel,
      IsLeadingPosition (ungradedCoordinates e (F.displacement u)) (labels c j) := by
    obtain ⟨⟨v, hv⟩, hlead⟩ := (mem_attainableLabels C N _).mp (hs (hc j))
    change ∃ u : K, F.displacement (⟨u.val, hK u.property⟩ : F.blockKernel) = v at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨⟨u.val, hK u.property⟩, hlead⟩
  exact F.generated_of_ranked_pair_words e (labels c) (colour c) (rank c)
    (fun a b hrank hcolour => exists_pair_path_of_same_colour_rank_le c a b hcolour hrank)
    htranslations hextra hlift M hM

end Erdos1162.CyclicBlockCoordinates
