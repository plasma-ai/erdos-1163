module

public import Erdos1162.BinaryKernelDisplacementRank
public import Erdos1162.BinaryMaximalLeadingWidth
import Erdos1162.LeadingCoordinates
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Singleton leading masks and an exponent-two top

For cyclic coordinates on sixteen pairs in a 2-group `U` acting transitively on the blocks, let `N`
be normal in `U`, contained in the block kernel and require at least four normal generators. If
every attainable leading label of its normal space has at most one digit,
`squares_act_trivially_of_singleton_kernel_masks` gives `g^2 = 1` for every block permutation `g`
induced by `U`. A stable subspace of dimension at most one in the binary permutation module of a
transitive action consists of constant functions.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration
open AlgebraicNormalForm BinaryMaximalLeadingWidth
open scoped BigOperators

private theorem constant_of_shift_fixed {G I : Type} [Group G] [MulAction G I]
    [IsPretransitive G I] (f : I → ZMod 2) (hf : ∀ g : G,shift g f = f) (x y : I) :
    f x = f y := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  simpa only [shift_apply,inv_smul_smul] using congrFun (hf g) (g • x)

/-- A stable binary line under a transitive action consists of constant functions. -/
private theorem constant_of_small_stable_space {G I : Type} [Group G] [MulAction G I]
    [IsPretransitive G I] [Finite I] {A : Submodule (ZMod 2) (I → ZMod 2)}
    (hA : Stable G A) (hdim : Module.finrank (ZMod 2) A ≤ 1)
    {f : I → ZMod 2} (hf : f ∈ A) (x y : I) : f x = f y := by
  classical
  let : Module.Finite (ZMod 2) A := Module.Finite.of_finite
  obtain ⟨b,hb⟩ := finrank_le_one_iff.mp hdim
  have hsingle (v : A) (hv : v ≠ 0) : v = b := by
    obtain ⟨c,hc⟩ := hb v
    rcases (show ∀ c : ZMod 2,c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · exact (hv (by simpa only [zero_smul] using hc.symm)).elim
    · simpa only [one_smul] using hc.symm
  apply constant_of_shift_fixed (G := G) f _ x y
  intro g
  by_cases h0 : f = 0
  · rw [h0,map_zero]
  · have hg0 : shift g f ≠ 0 := by
      intro hz
      apply h0
      funext i
      simpa only [shift_apply,inv_smul_smul,Pi.zero_apply] using congrFun hz (g • i)
    let v : A := ⟨f,hf⟩
    let w : A := ⟨shift g f,hA g f hf⟩
    have hv0 : v ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have hw0 : w ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
    exact congrArg Subtype.val ((hsingle w hw0).trans (hsingle v hv0).symm)

private def singletonMask (i : Fin 4) : Fin 16 :=
  ⟨(2^i.val) % 16,Nat.mod_lt _ (by decide)⟩

/-- The values of four polynomials with distinct singleton leading masks determine the point. -/
private theorem injective_eval_of_singleton_leading (v : Fin 4 → Fin 16 → ZMod 2)
    (hv : ∀ i, IsLeadingPosition (v i) (singletonMask i)) :
    Function.Injective (fun y => fun i => moebiusTransform (v i) y) := by
  intro x y hxy
  apply digitSet_injective
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hmask : (singletonMask i).val = 2 ^ i.val :=
      (by decide +kernel : ∀ j : Fin 4, (singletonMask j).val = 2 ^ j.val) i
    have hsingle : digitSet (singletonMask i) = {i} :=
      (by decide +kernel : ∀ j : Fin 4, digitSet (singletonMask j) = {j}) i
    have hrest :
        ∑ a ∈ Finset.univ.erase (singletonMask i), v i a * monomialFunction (digitSet a) x =
        ∑ a ∈ Finset.univ.erase (singletonMask i), v i a * monomialFunction (digitSet a) y := by
      apply Finset.sum_congr rfl
      intro a ha
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp ha).1 with hlt | hgt
      · have hsmall (j : Fin 4) (hj : j ∈ digitSet a) : j < i :=
          (val_lt_two_pow_iff a i.val).mp (hmask ▸ hlt) j hj
        have hs : digitSet a ⊆ digitSet x ↔ digitSet a ⊆ digitSet y :=
          ⟨fun h _ hj => (ih _ (hsmall _ hj)).mp (h hj),
            fun h _ hj => (ih _ (hsmall _ hj)).mpr (h hj)⟩
        simp only [monomialFunction_apply, hs]
      · simp only [(hv i).apply_eq_zero_of_lt hgt, zero_mul]
    have he := congrFun hxy i
    change moebiusTransform (v i) x = moebiusTransform (v i) y at he
    rw [moebiusTransform_apply, moebiusTransform_apply,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (singletonMask i)),
      ← Finset.sum_erase_add (f := fun a => v i a * monomialFunction (digitSet a) y)
        _ (Finset.mem_univ (singletonMask i)), hrest] at he
    have hi := mul_right_injective₀ (hv i).apply_ne_zero (add_left_cancel he)
    rw [hsingle, monomialFunction_singleton] at hi
    by_cases hx : i ∈ digitSet x <;> by_cases hy : i ∈ digitSet y <;>
      simp [coordinateFunction_apply, hx, hy] at hi ⊢

namespace CyclicBlockCoordinates

/-- If a normal bit space needs four generators and all its attainable
leading masks have support of size at most one, its original top action
has exponent two. -/
theorem squares_act_trivially_of_singleton_kernel_masks
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I] [Fact (Nat.Prime 2)]
    (hU : IsPGroup 2 U) (e : I ≃ Fin 16)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) (hRank : 4 ≤ normalGenerationNumber N)
    (hSmall : ∀ a ∈ BinaryQuadraticRigidity.attainableLabels
      (ungradedCoordinates e) (F.normalSpace N hN),(digitSet a).card ≤ 1) :
    ∀ g : F.blockPerm.range,g^2 = 1 := by
  classical
  let W := F.normalSpace N hN
  let A := binaryAugmentation F.blockPerm.range W
  let C := ungradedCoordinates e
  let S := leadingSet C W
  let T : Finset (Fin 16) := Finset.univ.filter (fun a => (digitSet a).card ≤ 1)
  have hST : S ⊆ T := by
    intro a ha
    obtain ⟨v,hv,hlead⟩ := mem_leadingSet.mp ha
    have ha' : a ∈ BinaryQuadraticRigidity.attainableLabels C W :=
      (BinaryQuadraticRigidity.mem_attainableLabels C W a).mpr ⟨⟨v,hv⟩,hlead⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,hSmall a ha'⟩
  have hTcard : T.card = 5 := by decide +kernel
  have hScard : S.card = Module.finrank (ZMod 2) W :=
    card_leadingSet (ungradedCoordinates_injective e) W
  have hWdim : Module.finrank (ZMod 2) W ≤ 5 :=
    hScard ▸ (Finset.card_le_card hST).trans_eq hTcard
  have hRankEq : normalGenerationNumber N + Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) W :=
    F.normalGen_add_finrank_augmentation hU N hN
  have hdisp (g : F.blockPerm.range) (v : W) : shift g v.val + v.val ∈ A :=
    Submodule.subset_span ⟨(g,v),rfl⟩
  have hApos : 0 < Module.finrank (ZMod 2) A := by
    by_contra! hz
    have hA0 : A = ⊥ := by
      symm
      apply Submodule.eq_of_le_of_finrank_le bot_le
      omega
    have hfix (v : W) (g : F.blockPerm.range) : shift g v.val = v.val := by
      have he := hdisp g v
      rw [hA0,Submodule.mem_bot] at he
      funext i
      exact CharTwo.add_eq_zero.mp (congrFun he i)
    let x := e.symm 0
    let ev : W →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj x).comp W.subtype
    have hev : Function.Injective ev := by
      intro v w he
      apply Subtype.ext
      funext y
      have hv := constant_of_shift_fixed v.val (hfix v) y x
      have hw := constant_of_shift_fixed w.val (hfix w) x y
      exact hv.trans (he.trans hw)
    have hw := LinearMap.finrank_le_finrank_of_injective hev
    rw [Module.finrank_self] at hw
    omega
  have hA1 : Module.finrank (ZMod 2) A ≤ 1 := by omega
  have hSTeq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
  have hsingle (i : Fin 4) : singletonMask i ∈ S := by
    rw [hSTeq]
    exact (by decide +kernel : ∀ i : Fin 4,singletonMask i ∈
      (Finset.univ : Finset (Fin 16)).filter (fun a => (digitSet a).card ≤ 1)) i
  choose v hvW hvLead using fun i => mem_leadingSet.mp (hsingle i)
  have hEval (f : I → ZMod 2) (x : I) : moebiusTransform (C f) (e x) = f x := by
    change moebiusTransform (moebiusTransform (fun j => f (e.symm j))) (e x) = f x
    rw [moebiusTransform_involutive,Equiv.symm_apply_apply]
  have hpoint : Function.Injective (fun x : I => fun i : Fin 4 => v i x) := by
    intro x y he
    apply e.injective
    apply injective_eval_of_singleton_leading (fun i => C (v i)) hvLead
    funext i
    change moebiusTransform (C (v i)) (e x) = moebiusTransform (C (v i)) (e y)
    rw [hEval,hEval]
    exact congrFun he i
  have hAstable : Stable F.blockPerm.range A := by
    let : (relativeBurnsideDenominator N).Normal :=
      inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
    rw [show A = binaryAugmentation F.blockPerm.range (F.normalSpace N hN) from rfl,
      ← F.normalSpace_relativeDenominator_eq_augmentation N hN]
    exact F.normalSpace_stable _ _
  intro g
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (g^2) • x = x
  apply hpoint
  funext i
  change v i ((g^2) • x) = v i x
  have h := constant_of_small_stable_space hAstable hA1
    (hdisp g⁻¹ ⟨v i,hvW i⟩) (g • x) x
  change (shift g⁻¹ (v i) + v i) (g • x) = (shift g⁻¹ (v i) + v i) x at h
  simp only [Pi.add_apply,shift_apply,inv_inv] at h
  rw [pow_two,mul_smul]
  exact add_right_cancel (h.trans (add_comm _ _))

/-- info: 'Erdos1162.CyclicBlockCoordinates.squares_act_trivially_of_singleton_kernel_masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms squares_act_trivially_of_singleton_kernel_masks

end CyclicBlockCoordinates
end Erdos1162
