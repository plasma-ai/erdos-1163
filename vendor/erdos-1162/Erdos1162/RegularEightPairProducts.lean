module

public import Erdos1162.BinaryPairProducts
public import Erdos1162.BinaryOneExtraSeed
public import Erdos1162.ElementaryEightKernelBound
import Erdos1162.ElementaryEightModuleSeeds
import Mathlib.Tactic

/-!
# Generation bound when every pair flip lies in the kernel

For pair coordinates with elementary transitive top on eight blocks, assume the block kernel's flip
space contains every flip supported on two distinct blocks. Then
`generated_le_three_of_elementary_eight_top_with_pairs` shows that every `U`-stable subspace of
`X → ZMod 2` is spanned by the `U`-translates of at most three vectors, where `X` is the point set.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration Equiv MulAction

private theorem eq_top_of_singletons {I : Type} [Fintype I] [DecidableEq I]
    {W : Submodule (ZMod 2) (I → ZMod 2)} (hW : ∀ i : I, Pi.single i 1 ∈ W) : W = ⊤ := by
  apply top_unique
  rw [← LinearMap.iSup_range_single (ZMod 2) (fun _ : I => ZMod 2)]
  refine iSup_le fun i => ?_
  rintro _ ⟨a,rfl⟩
  simpa only [LinearMap.single_apply,← Pi.single_smul,smul_eq_mul,mul_one] using
    W.smul_mem a (hW i)

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

private theorem product_span_top_of_nonconstant [IsPretransitive F.blockPerm.range (Fin 8)]
    {M : Submodule (ZMod 2) (X → ZMod 2)} (hM : Stable U M)
    (hK : ∀ i j : Fin 8, i ≠ j →
      Pi.single i 1 + Pi.single j 1 ∈ F.normalSpace F.blockKernel le_rfl)
    {s : Fin 8 → ZMod 2} (hs : s ∈ F.pairSumLayer M) {i j : Fin 8}
    (hi : s i = 1) (hj : s j = 0) :
    Submodule.span (ZMod 2) (F.pairProducts M) = ⊤ := by
  apply eq_top_of_singletons
  intro n
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq F.blockPerm.range i n
  have hij : g • i ≠ g • j := by
    intro h
    have he : i = j := by
      simpa only [inv_smul_smul] using congrArg (fun x : Fin 8 => g⁻¹ • x) h
    rw [he,hj] at hi
    exact zero_ne_one hi
  let v := shift g s
  have hvi : v (g • i) = 1 := by rw [show v = shift g s by rfl,shift_apply,inv_smul_smul,hi]
  have hvj : v (g • j) = 0 := by rw [show v = shift g s by rfl,shift_apply,inv_smul_smul,hj]
  apply Submodule.subset_span
  refine ⟨Pi.single (g • i) 1 + Pi.single (g • j) 1,hK _ _ hij,v,
    F.pairSumLayer_stable hM g s hs,?_⟩
  funext q
  change (Pi.single (g • i) 1 : Fin 8 → ZMod 2) q =
    ((Pi.single (g • i) 1 : Fin 8 → ZMod 2) q + (Pi.single (g • j) 1 : Fin 8 → ZMod 2) q) * v q
  by_cases hqi : q = g • i
  · subst q
    simp [hij,hvi]
  · by_cases hqj : q = g • j
    · subst q
      simp [hij.symm,hvj]
    · simp [hqi,hqj]

private theorem product_span_sup_singleton_top_of_one
    {M : Submodule (ZMod 2) (X → ZMod 2)}
    (hK : ∀ i j : Fin 8, i ≠ j →
      Pi.single i 1 + Pi.single j 1 ∈ F.normalSpace F.blockKernel le_rfl)
    (hone : (1 : Fin 8 → ZMod 2) ∈ F.pairSumLayer M) :
    Submodule.span (ZMod 2) (F.pairProducts M) ⊔
      Submodule.span (ZMod 2) {Pi.single (0 : Fin 8) (1 : ZMod 2)} = ⊤ := by
  let P := Submodule.span (ZMod 2) (F.pairProducts M)
  let z : Fin 8 → ZMod 2 := Pi.single 0 1
  let W := P ⊔ Submodule.span (ZMod 2) {z}
  change W = ⊤
  have hZW : Submodule.span (ZMod 2) {z} ≤ W := le_sup_right
  have hPW : P ≤ W := le_sup_left
  have hz : z ∈ W := hZW (Submodule.subset_span (Set.mem_singleton z))
  apply eq_top_of_singletons
  intro i
  by_cases hi : i = 0
  · subst i
    exact hz
  · have hp : Pi.single i 1 + z ∈ P := by
      apply Submodule.subset_span
      refine ⟨Pi.single i 1 + z,hK i 0 hi,1,hone,?_⟩
      funext j
      change ((Pi.single i 1 : Fin 8 → ZMod 2) + z) j =
        ((Pi.single i 1 : Fin 8 → ZMod 2) + z) j * 1
      rw [mul_one]
    have hall := W.add_mem (hPW hp) hz
    have hz2 : z+z=0 := funext fun j =>
      (show ∀ a : ZMod 2,a+a=0 by decide +kernel) (z j)
    simpa only [add_assoc,hz2,add_zero] using hall

private theorem generated_by_one_of_constant (S : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hS : ∀ s ∈ S, ∀ i j, s i = s j) (hone : (1 : Fin 8 → ZMod 2) ∈ S) :
    Generated F.blockPerm.range S 1 := by
  let seeds : Fin 1 → S := fun _ => ⟨1,hone⟩
  let W := Submodule.span (ZMod 2) (Set.range fun gi : F.blockPerm.range × Fin 1 =>
    shift gi.1 (seeds gi.2).val)
  have hshift (g : F.blockPerm.range) : shift g (1 : Fin 8 → ZMod 2) = 1 := rfl
  refine ⟨seeds,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    change shift g (1 : Fin 8 → ZMod 2) ∈ S
    rw [hshift]
    exact hone
  · have hW : (1 : Fin 8 → ZMod 2) ∈ W := Submodule.subset_span ⟨(1,0),hshift 1⟩
    intro s hs
    have he : s 0 • (1 : Fin 8 → ZMod 2) = s := by
      funext i
      change s 0 * 1 = s i
      rw [mul_one,hS s hs 0 i]
    rw [← he]
    exact W.smul_mem (s 0) hW

/-- On the actual elementary eight-point top, all two-support flip vectors
force width at most three in every stable function submodule. -/
theorem generated_le_three_of_elementary_eight_top_with_pairs
    [IsPretransitive F.blockPerm.range (Fin 8)] (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (hK : ∀ i j : Fin 8, i ≠ j →
      Pi.single i 1 + Pi.single j 1 ∈ F.normalSpace F.blockKernel le_rfl)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 3 := by
  classical
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq g)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  have hwidth (S : Submodule (ZMod 2) (Fin 8 → ZMod 2))
      (hS : Stable F.blockPerm.range S) : Generated F.blockPerm.range S 3 :=
    generated_of_xor_chart e c hc he S hS ElementaryEightModule.regular_three_seeds
  let S := F.pairSumLayer M
  let L := F.pairConstantLayer M
  by_cases hconstant : ∀ s ∈ S, ∀ i j, s i = s j
  · by_cases hS0 : S = ⊥
    · have hzero : Generated F.blockPerm.range S 0 := by
        refine ⟨Fin.elim0,?_⟩
        apply le_antisymm _ (hS0 ▸ bot_le)
        rw [hS0]
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨_,i⟩,rfl⟩
        exact Fin.elim0 i
      simpa only [Nat.zero_add] using
        F.generated_of_pair_layers M hM hzero (hwidth L (F.pairConstantLayer_stable hM))
    · have hone : (1 : Fin 8 → ZMod 2) ∈ S := by
        have h : ∃ s ∈ S, s ≠ (0 : Fin 8 → ZMod 2) := by
          by_contra! h
          apply hS0
          apply bot_unique
          intro s hs
          rw [Submodule.mem_bot]
          exact h s hs
        obtain ⟨s,hs,hn⟩ := h
        have hs0 : s 0 ≠ 0 := by
          intro hz
          apply hn
          funext i
          exact (hconstant s hs i 0).trans hz
        have hs1 : s 0 = 1 :=
          ((show ∀ z : ZMod 2,z=0 ∨ z=1 by decide +kernel) (s 0)).resolve_left hs0
        have heq : s = 1 := funext fun i => (hconstant s hs i 0).trans hs1
        exact heq ▸ hs
      have hp := F.product_span_sup_singleton_top_of_one hK hone
      have hseed := exists_one_seed_of_span_sup_singleton_eq_top (K := F.blockPerm.range) (L := L) hp
      have htwo := F.generated_of_pair_layers_with_products M hM
        (F.generated_by_one_of_constant S hconstant hone) hseed
      exact Generated.mono hM (by decide : 1+1≤3) htwo
  · push Not at hconstant
    obtain ⟨s,hs,i,j,hij⟩ := hconstant
    have hcases : (s i = 1 ∧ s j = 0) ∨ (s j = 1 ∧ s i = 0) :=
      (show ∀ a b : ZMod 2,a ≠ b → (a=1 ∧ b=0) ∨ (b=1 ∧ a=0) by decide +kernel) _ _ hij
    have hp : Submodule.span (ZMod 2) (F.pairProducts M) = ⊤ := by
      rcases hcases with h | h
      · exact F.product_span_top_of_nonconstant hM hK hs h.1 h.2
      · exact F.product_span_top_of_nonconstant hM hK hs h.1 h.2
    have hn := F.generated_of_pair_layers_with_products M hM (b := 0)
      (hwidth S (F.pairSumLayer_stable hM)) ⟨Fin.elim0, (show L ≤ _ from hp.symm ▸ le_top).trans le_sup_right⟩
    simpa only [Nat.add_zero] using hn

/-- info: 'Erdos1162.CyclicBlockCoordinates.generated_le_three_of_elementary_eight_top_with_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generated_le_three_of_elementary_eight_top_with_pairs

end Erdos1162.CyclicBlockCoordinates
