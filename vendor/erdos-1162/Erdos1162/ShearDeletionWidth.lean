module

public import Erdos1162.BinaryCriticalPairWidth
public import Erdos1162.BinaryHeadThreeGenericPaths
public import Erdos1162.BinaryLeadingRelationWidth

/-!
# Shear-deletion order and seven seeds over sixteen blocks

Suppose `U` acts in cyclic block coordinates of modulus two on sixteen blocks, and its block action
realizes the four translations and the top shear. For a binary function on the blocks,
`exists_leading_translate_of_headRaises` realizes each move in the shear-deletion order within the
span of its translates. If a subgroup normal in `U` and contained in the block kernel needs at least
three normal generators, every `U`-stable subspace of `X → ZMod 2` on the point set `X` is generated
by the `U`-translates of at most seven vectors (`generated_seven_of_kernel_normalGen_ge_three`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)
open BinaryHeadThreeTopPaths (HeadRaises topWeight topRel_refl topRel_trans topRel_weight_lt)
open BinaryHeadFourChainCertificate (exists_generic_pair_path_of_same_colour_rank_le)

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem headRaises_iff_delete_or_shear :
    ∀ a b : Fin 16, HeadRaises a b ↔ Below b a ∨
      (a.val % 2 = 1 ∧ a.val < 8 ∧ Below b (shearTarget a)) := by
  decide +kernel

/-- Translations and the top shear move a leading monomial down the shear-deletion
order within the span of the translates of the original vector. -/
theorem exists_leading_translate_of_headRaises (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j,
      F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hshear : ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    (v : I → ZMod 2) {a b : Fin 16} (hab : HeadRaises a b)
    (ha : IsLeadingCoordinate (ungradedCoordinates e) v a) :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    ∃ w ∈ translateSpan U v, IsLeadingCoordinate (ungradedCoordinates e) w b := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  have htrans : ∀ i : Fin 4, ∃ u : U, ∀ j : Fin 16,
      u⁻¹ • e.symm j = e.symm (translate j i) := htranslations
  rcases (headRaises_iff_delete_or_shear a b).mp hab with hbelow | ⟨hodd, hsmall, hbelow⟩
  · exact exists_leading_translate_of_below e htrans v a b hbelow ha
  · obtain ⟨u, hu⟩ := hshear
    let w := shift u v - v
    have hw : w ∈ translateSpan U v := shift_sub_mem_translateSpan U v u (mem_translateSpan_self U v)
    have hlead := F.top_hasLeading_shift_sub_extra e u hu v a ha hodd hsmall
    obtain ⟨w', hw', hlead'⟩ := exists_leading_translate_of_below e htrans w _ b hbelow hlead
    have hspan : translateSpan U w ≤ translateSpan U v := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      have hd := shift_sub_mem_translateSpan U v g hw
      change shift g w ∈ translateSpan U v
      simpa only [sub_add_cancel] using (translateSpan U v).add_mem hd hw
    exact ⟨w', hspan hw', hlead'⟩

private theorem exists_unrelatedTriple_of_not_generated_two {G Y : Type*}
    [Group G] [MulAction G Y]
    (W : Submodule (ZMod 2) (Y → ZMod 2)) (hW : Stable G W)
    (C : (Y → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (hstep : ∀ (v : W) (a b : Fin 16), HeadRaises a b → IsLeadingCoordinate C v.val a →
      ∃ w ∈ translateSpan G v.val, IsLeadingCoordinate C w b)
    (hgen : ¬ Generated G W 2) :
    ∃ t : Fin 36, ∀ k, ∃ v : W, IsLeadingCoordinate C v.val (unrelatedTriple t k) := by
  classical
  let s := attainableLabels C W
  let covers (v : W) (a : Fin 16) :=
    ∃ w ∈ translateSpan G v.val, IsLeadingCoordinate C w a
  let remaining (v w : W) := s.filter fun a => ¬ covers v a ∧ ¬ covers w a
  -- Two seeds that account for all leading labels would generate the space.
  have hremaining (v w : W) : (remaining v w).Nonempty := by
    by_contra hempty
    apply hgen
    apply generated_of_leading_seeds G W hW C hC (![v, w] : Fin 2 → W)
    intro z hz a ha
    by_cases hv : covers v a
    · exact ⟨0, hv⟩
    by_cases hw : covers w a
    · exact ⟨1, hw⟩
    have hs : a ∈ s := (mem_attainableLabels C W a).mpr ⟨⟨z, hz⟩, ha⟩
    exact (hempty ⟨a, Finset.mem_filter.mpr ⟨hs, hv, hw⟩⟩).elim
  have hincomp {a b : Fin 16} {v : W} (hv : IsLeadingCoordinate C v.val a)
      (hb : ¬ covers v b) (hweight : topWeight b ≤ topWeight a) :
      IncompRel HeadRaises a b := by
    have hab : ¬ HeadRaises a b := fun h => hb (hstep v a b h hv)
    have hne : a ≠ b := fun h => hab (h ▸ topRel_refl a)
    exact ⟨hab, fun h => (not_lt_of_ge hweight) (topRel_weight_lt b a h hne)⟩
  -- Pick the first two labels by weight among those still uncovered.
  obtain ⟨a₀, ha₀⟩ := hremaining 0 0
  have hs : s.Nonempty := ⟨a₀, (Finset.mem_filter.mp ha₀).1⟩
  obtain ⟨a, ha, hamax⟩ := s.exists_max_image topWeight hs
  obtain ⟨v, hv⟩ := (mem_attainableLabels C W a).mp ha
  obtain ⟨b, hb, hbmax⟩ := (remaining v v).exists_max_image topWeight (hremaining v v)
  obtain ⟨hbs, hbv, _⟩ := Finset.mem_filter.mp hb
  obtain ⟨w, hw⟩ := (mem_attainableLabels C W b).mp hbs
  obtain ⟨c, hc⟩ := hremaining v w
  obtain ⟨hcs, hcv, hcw⟩ := Finset.mem_filter.mp hc
  have hab := hincomp hv hbv (hamax b hbs)
  have hac := hincomp hv hcv (hamax c hcs)
  have hbc := hincomp hw hcw (hbmax c (Finset.mem_filter.mpr ⟨hcs, hcv, hcv⟩))
  have hne {x y : Fin 16} (h : IncompRel HeadRaises x y) : x ≠ y :=
    fun he => h.1 (he ▸ topRel_refl x)
  let labels : Finset (Fin 16) := {a, b, c}
  have hcard : 3 ≤ labels.card := by
    simp [labels, hne hab, hne hac, hne hbc]
  have hanti : IsAntichain HeadRaises (labels : Set (Fin 16)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, labels, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals
      first
      | exact (hxy rfl).elim
      | exact hab.1
      | exact hab.2
      | exact hac.1
      | exact hac.2
      | exact hbc.1
      | exact hbc.2
  obtain ⟨t, ht⟩ := exists_unrelatedTriple_mem hcard hanti
  refine ⟨t, fun k => (mem_attainableLabels C W _).mp ?_⟩
  have hk := ht k
  simp only [labels, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h <;> rw [h]
  exacts [ha, hbs, hcs]

/-- If the four translations and the top shear are realized and a normal subgroup of the
block kernel needs at least three normal generators, seven seeds generate every invariant
subspace of functions on the points. -/
theorem generated_seven_of_kernel_normalGen_ge_three [Fact (Nat.Prime 2)]
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j,
      F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hshear : ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    (hgen : 3 ≤ normalGenerationNumber N)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 7 := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  have htwo : ¬ Generated U (F.normalSpace N hN) 2 := by
    intro h
    have hle := F.normalGen_le_of_binary_generated N hN 2 h
    omega
  obtain ⟨t, ht⟩ := exists_unrelatedTriple_of_not_generated_two (F.normalSpace N hN)
    (F.binary_normalSpace_stable N hN) (ungradedCoordinates e) (ungradedCoordinates_injective e)
    (fun v a b hab hv => F.exists_leading_translate_of_headRaises e htranslations hshear v.val hab hv)
    htwo
  have hlifts (k : Fin 3) : ∃ u : F.blockKernel,
      IsLeadingPosition (ungradedCoordinates e (F.displacement u)) (unrelatedTriple t k) := by
    obtain ⟨⟨v, hv⟩, hlead⟩ := ht k
    change ∃ u : N, F.displacement (⟨u.val, hN u.property⟩ : F.blockKernel) = v at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨⟨u.val, hN u.property⟩, hlead⟩
  exact F.generated_of_ranked_pair_words e (unrelatedTriple t) (chainColour t) (chainRank t)
    (fun a b hrank hcolour => exists_generic_pair_path_of_same_colour_rank_le t a b hcolour hrank)
    htranslations hshear hlifts M hM

end Erdos1162.CyclicBlockCoordinates
