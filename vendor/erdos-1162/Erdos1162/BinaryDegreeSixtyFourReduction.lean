module

public import Erdos1162.TransitiveTwoGroupNormalGeneration

/-!
# Quarter bound in degree sixty-four from degree-32 module widths

`BinaryDegreeThirtyTwoNormalWidth r m` asserts that for a transitive 2-group `T` on 32 points `I`
with a normal subgroup of normal generation number at least `r`, every `T`-stable subspace of
`I → ZMod 2` is spanned by translates of at most `m` vectors. Assuming this for `(r,m) = (9,7)` and
`(10,6)`, `binary_degree_sixty_four_normalGen_le_sixteen` bounds the normal generation number of
every normal subgroup of a transitive 2-group of degree 64 by sixteen.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

open BinaryPermutationGeneration

/-- The width of the literal degree-32 permutation module when an
actual normal subgroup has at least the specified normal rank. -/
def BinaryDegreeThirtyTwoNormalWidth (r m : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (T : Subgroup (Perm I)) [IsPretransitive T I],
    IsPGroup 2 T → Nat.card I = 32 → ∀ (D : Subgroup T) [D.Normal], r ≤ normalGenerationNumber D →
    ∀ M : Submodule (ZMod 2) (I → ZMod 2), Stable T M → Generated T M m

/-- A uniform bound on stable subspaces for the actual top counts the
normal kernel of the full action with the same number of generators. -/
private theorem normalGen_le_of_original_top_width {X I : Type} [Finite X] [Finite I]
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I) (m : ℕ)
    (h : ∀ M : Submodule (ZMod 2) (I → ZMod 2), Stable F.blockPerm.range M → Generated F.blockPerm.range M m)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) : normalGenerationNumber N ≤ m := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : MulAction U I := MulAction.compHom I F.blockPerm
  have hshift (u : U) (v : I → ZMod 2) : shift (F.blockPerm.rangeRestrict u) v = shift u v := by
    funext i
    change v ((F.blockPerm u)⁻¹ i) = v (F.blockPerm u⁻¹ i)
    rw [map_inv]
  have hstable : Stable F.blockPerm.range (F.normalSpace N hN) := by
    intro g v hv
    obtain ⟨u, rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    rw [hshift]
    exact F.binary_normalSpace_stable N hN u v hv
  exact F.normalGenerationNumber_le_of_generated hN (h _ hstable)

/-- The degree-64 boundary reduces to two high-rank module widths at the
actual normal image in the degree-32 top. -/
theorem binary_degree_sixty_four_normalGen_le_sixteen
    (hNine : BinaryDegreeThirtyTwoNormalWidth 9 7)
    (hTen : BinaryDegreeThirtyTwoNormalWidth 10 6)
    {X : Type} [Finite X] (U : Subgroup (Perm X))
    [IsPretransitive U X] (hU : IsPGroup 2 U) (h64 : Nat.card X = 64)
    (N : Subgroup U) [N.Normal] : normalGenerationNumber N ≤ 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hT, hTop⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) inferInstance hU (Fin 32) (by simp [h64])
  let : IsPretransitive F.blockPerm.range (Fin 32) := hT
  let f := F.blockPerm.rangeRestrict
  let D := N.map f
  let : D.Normal := Subgroup.Normal.map inferInstance f F.blockPerm.rangeRestrict_surjective
  have h32 := Nat.card_fin 32
  have hD : normalGenerationNumber D ≤ 10 := by
    simpa [h32] using normalGenerationNumber_le_card_div_four_add_two hTop hT D
  have hext (c : ℕ) (hwidth : ∀ M : Submodule (ZMod 2) (Fin 32 → ZMod 2),
      Stable F.blockPerm.range M → Generated F.blockPerm.range M c) :
      normalGenerationNumber N ≤ c + normalGenerationNumber D := by
    have hker : normalGenerationNumber (N ⊓ f.ker) ≤ c := by
      rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _]
      exact normalGen_le_of_original_top_width F c hwidth (N ⊓ F.blockKernel) inf_le_right
    exact normalGenerationNumber_le_add_of_le f F.blockPerm.rangeRestrict_surjective N hker le_rfl
  by_cases hel : ∀ u : U, (F.blockPerm u)^2 = 1
  · have he := F.normalGenerationNumber_le_choose_half_add hU hT hel 5 (by simp) N
    have hn : (5:ℕ).choose (5/2) + 5 = 15 := by decide +kernel
    rw [hn] at he
    omega
  by_cases hlarge : 10 ≤ normalGenerationNumber D
  · exact (hext 6 (hTen F.blockPerm.range hTop h32 D hlarge)).trans (by omega)
  by_cases hhigh : 9 ≤ normalGenerationNumber D
  · have h₉ := hext 7 (hNine F.blockPerm.range hTop h32 D hhigh)
    omega
  · have h₈ := F.normalGenerationNumber_le_card_div_four_add_map hU hT (not_forall.mp hel) N
    change normalGenerationNumber N ≤ Nat.card (Fin 32) / 4 + normalGenerationNumber D at h₈
    omega

end Erdos1162

/-- info: 'Erdos1162.binary_degree_sixty_four_normalGen_le_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.binary_degree_sixty_four_normalGen_le_sixteen
