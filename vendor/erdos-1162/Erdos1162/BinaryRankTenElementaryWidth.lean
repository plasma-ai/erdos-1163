module

public import Erdos1162.BinaryElementarySixteenTranslations
public import Erdos1162.BinaryPairCommonShearWidth
public import Erdos1162.BinaryFrameRankTransfer
public import Erdos1162.BinaryRankTenWidthReduction
public import Erdos1162.BinaryGradedDerivative

/-!
# Width six over an elementary sixteen-block top at rank ten

For an action of `U` on `X` with an elementary abelian transitive top on sixteen pair blocks,
suppose the pair kernel needs exactly six ambient normal generators. Every `U`-stable subspace of
`X → ZMod 2` is then spanned by translates of at most six vectors
(`generated_six_of_rank_six_elementary_kernel`). The degree-thirty-two width bound
`BinaryDegreeThirtyTwoNormalWidth 10 6` therefore reduces to the nonelementary case with four kernel
normal generators and a rank-six top (`binary_degree_thirty_two_width_six_of_nonelementary_frames`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration AlgebraicNormalForm
open AlgebraicNormalForm (digitSet)
open BinaryQuadraticRigidity AlgebraicNormalForm

private theorem quadratic_shear_has_low_mask : ∀ a b : Fin 16, 11 ≤ a.val →
    digitSet b ∈ commonShearFamily → gradedMask a ≠ b := by
  decide +kernel

/-- Rank six in the literal kernel over a regular elementary top forces
all common shears and gives width six on the original degree-32 action. -/
theorem generated_six_of_rank_six_elementary_kernel
    {X I : Type} [Finite I] {U : Subgroup (Equiv.Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [MulAction.IsPretransitive F.blockPerm.range I]
    (h16 : Nat.card I = 16) (hpow : ∀ u : U, (F.blockPerm u)^2 = 1)
    (hrank : normalGenerationNumber F.blockKernel = 6)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  obtain ⟨e, htranslations⟩ := F.exists_elementary_sixteen_translations h16 hpow
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let W := F.normalSpace F.blockKernel le_rfl
  have hW : Stable U W := F.binary_normalSpace_stable F.blockKernel le_rfl
  have hn : ¬ Generated U W 5 := by
    intro h
    have hh := F.normalGen_le_of_binary_generated F.blockKernel le_rfl 5 h
    omega
  have hT : ∀ i : Fin 4, ∃ u : U, ∀ j, u⁻¹ • e.symm j = e.symm (translate j i) := htranslations
  have hQ := quadratic_eq_of_not_generated_five W hW (gradedCoordinates e)
    (gradedCoordinates_injective e) (fun v _ a b hba hv =>
      exists_leading_translate_of_below e hT v a b hba hv) hn
  apply F.generated_six_of_translations_and_shears e htranslations _ M hM
  intro b hb
  let v : I → ZMod 2 := fun x => monomialFunction (digitSet b) (e x)
  have hv : v ∈ W := by
    rw [hQ]
    intro a ha
    change gradedCoordinates e v a = 0
    have hfun : (fun j => v (e.symm j)) = monomialFunction (digitSet b) := by
      funext j
      simp only [v, Equiv.apply_symm_apply]
    change moebiusTransform (fun j => v (e.symm j)) (gradedMask a) = 0
    rw [hfun, moebiusTransform_monomialFunction]
    simp [quadratic_shear_has_low_mask a b ha hb]
  change ∃ k : F.blockKernel, F.displacement k = v at hv
  obtain ⟨k,hk⟩ := hv
  refine ⟨k, ?_⟩
  intro j
  rw [hk]
  exact congrArg (monomialFunction (digitSet b)) (e.apply_symm_apply j)

end Erdos1162.CyclicBlockCoordinates

namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration

/-- The degree-32 rank-ten width bound reduces to the non-elementary
sixteen-block top. -/
theorem binary_degree_thirty_two_width_six_of_nonelementary_frames
    (h : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      [IsPretransitive U X] (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card X = 32 → Nat.card I = 16 →
      (¬ ∀ u : U, (F.blockPerm u)^2 = 1) → normalGenerationNumber F.blockKernel = 4 → Group.rank F.blockPerm.range = 6 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 6) :
    BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  refine @binary_degree_thirty_two_width_six_of_frame_branches ?_ h
  intro X I _ _ U _ F _ _ _ h16 hpow hK _ M hM
  exact F.generated_six_of_rank_six_elementary_kernel h16 hpow hK M hM

end Erdos1162
