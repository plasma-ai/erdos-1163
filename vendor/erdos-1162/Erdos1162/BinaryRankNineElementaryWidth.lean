module

public import Erdos1162.BinaryMiddleNormalBounds
public import Erdos1162.DegreeEightOrdinaryRank
public import Erdos1162.BinaryElementarySixteenTranslations
public import Erdos1162.BinaryMaximalLeadingWidth
public import Erdos1162.BinaryPairFiveLeadingShears
public import Erdos1162.BinaryRankNineQuadraticCoverage

/-!
# Width six at rank nine with an elementary sixteen-block top

Suppose `U` acts on `X` with an elementary abelian transitive top on sixteen pair blocks. If a
subgroup normal in `U` and contained in the pair kernel needs at least five ambient normal
generators, each `U`-stable subspace of `X → ZMod 2` is spanned by translates of at most six vectors
(`generated_le_six_of_elementary_sixteen_kernel_rank_five`). The same bound follows if any normal
subgroup needs at least nine ambient normal generators
(`generated_le_six_of_normal_rank_nine_elementary_top`), or if `U` is a 2-group of rank at least
nine (`generated_le_six_of_rank_nine_elementary_top`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open BinaryMaximalLeadingWidth (maximalMasks ungradedCoordinates
  generated_of_maximal_boolean_masks exists_leading_translate_of_below)
open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)
open AlgebraicNormalForm (digitSet)
open BinaryRankNineQuadraticCoverage (exists_allowed_below_of_five_le_card)
open BinaryPermutationGeneration

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {X I : Type} [Finite I] {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)
variable [MulAction.IsPretransitive F.blockPerm.range I]

/-- If the sixteen-point top is elementary and a normal subgroup of the
pair kernel has at least five normal generators, the module width is six. -/
theorem generated_le_six_of_elementary_sixteen_kernel_rank_five (h16 : Nat.card I = 16)
    (helem : ∀ u : U, (F.blockPerm u)^2 = 1) (N : Subgroup U) [N.Normal]
    (hN : N ≤ F.blockKernel) (hker : 5 ≤ normalGenerationNumber N)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  obtain ⟨e, htrans⟩ := F.exists_elementary_sixteen_translations h16 helem
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let W := F.normalSpace N hN
  let s := attainableLabels (ungradedCoordinates e) W
  let maxima := maximalMasks s
  have hW : Stable U W := F.binary_normalSpace_stable N hN
  have hgen : Generated U W maxima.card :=
    generated_of_maximal_boolean_masks e htrans W hW
  have hmax : 5 ≤ maxima.card := hker.trans (F.normalGen_le_of_binary_generated N hN _ hgen)
  have hanti : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (maxima : Set (Fin 16)) := by
    intro a ha b hb hne hab
    obtain ⟨_, h⟩ := Finset.mem_filter.mp (show a ∈ maximalMasks s from ha)
    exact hne ((h b (Finset.mem_filter.mp (show b ∈ maximalMasks s from hb)).1 hab).symm)
  obtain ⟨Q, hQ, hcoverage⟩ := exists_allowed_below_of_five_le_card maxima hanti hmax
  apply F.generated_six_of_leading_shears_except e Q hQ htrans _ M hM
  intro b hb
  obtain ⟨a, ha, hab⟩ := hcoverage b hb
  have has : a ∈ s := (Finset.mem_filter.mp (show a ∈ maximalMasks s from ha)).1
  obtain ⟨v, hv⟩ := (mem_attainableLabels (ungradedCoordinates e) W a).mp has
  obtain ⟨w, hw, hlead⟩ := exists_leading_translate_of_below e htrans v.val a b hab hv
  have hspan : translateSpan U v.val ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact hW u _ v.property
  have hwW := hspan hw
  change ∃ n : N, F.displacement (⟨n.val, hN n.property⟩ : F.blockKernel) = w at hwW
  obtain ⟨n, rfl⟩ := hwW
  exact ⟨⟨n.val, hN n.property⟩, hlead⟩

/-- Any actual normal subgroup of rank at least nine suffices when the
sixteen-point top is elementary. -/
theorem generated_le_six_of_normal_rank_nine_elementary_top [Finite X]
    (h16 : Nat.card I = 16) (helem : ∀ u : U, (F.blockPerm u)^2 = 1)
    (D : Subgroup U) [D.Normal] (hD : 9 ≤ normalGenerationNumber D)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  let f := F.blockPerm.rangeRestrict
  let i := Classical.choice (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  have htop : normalGenerationNumber (D.map f) ≤ 4 :=
    F.normalGen_image_le_log_of_elementary_top i helem D 4 h16
  have hsum := normalGenerationNumber_le_add_of_le f F.blockPerm.rangeRestrict_surjective D
    le_rfl htop
  have hker : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict F.blockPerm
  rw [hker] at hsum
  exact F.generated_le_six_of_elementary_sixteen_kernel_rank_five h16 helem
    (D ⊓ F.blockKernel) inf_le_right (by omega) M hM

/-- The elementary-top branch of the degree-thirty-two rank-nine width
bound, with width six on the original action. -/
theorem generated_le_six_of_rank_nine_elementary_top [Finite X]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hhigh : 9 ≤ Group.rank U)
    (helem : ∀ u : U, (F.blockPerm u)^2 = 1)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  let : Group.IsNilpotent U := hU.isNilpotent
  exact F.generated_le_six_of_normal_rank_nine_elementary_top h16 helem ⊤
    (by rwa [normalGenerationNumber_top_eq_rank]) M hM

/-- info: 'Erdos1162.CyclicBlockCoordinates.generated_le_six_of_rank_nine_elementary_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generated_le_six_of_rank_nine_elementary_top

end Erdos1162.CyclicBlockCoordinates
