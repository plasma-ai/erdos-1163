module

public import Erdos1162.BinaryPairCommonShearWidth
public import Erdos1162.BinaryEightPairCoordinates
public import Erdos1162.BinaryPairCanonicalLabels
public import Erdos1162.PairLabels
public import Erdos1162.PrimeTranslationNormalRank
public import Erdos1162.TriangularCoordinates
import Mathlib.Data.ZMod.Basic

/-!
# Common inner frame for sixteen-point binary pair actions

`HasCommonInnerRows` requires four specified translations and offsets in an eight-pair inner action.
Assuming these rows and the common shears in the outer kernel normal space,
`generated_six_of_common_inner_rows` shows that each invariant subspace of the binary permutation
module on the original points is spanned by the group translates of at most six vectors. With the
same rows, `generated_six_of_common_inner_full_constant` obtains this bound when the pair-constant
layer is full and the pair-sum layer contains the constant one vector.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162

open Equiv AlgebraicNormalForm BinaryPermutationGeneration
open AlgebraicNormalForm

/-- The labels of the sixteen points: the permutation `ρ` of the sixteen indices with
`ρ(b + 2ℓ₁(j) + 4ℓ₂(j) + 8ℓ₃(j)) = j + 8b` for the pair label `ℓ(j) = (ℓ₁(j), ℓ₂(j), ℓ₃(j))`.
So `ρ⁻¹` gives the point `(j, b)` the index whose digit `0` is `b` and whose digits `1, 2, 3`
are `ℓ(j)`. -/
def sixteenPointLabels : Perm (Fin 16) :=
  ((Equiv.prodComm (Fin 8) (ZMod 2)).trans
      (((Equiv.refl (ZMod 2)).prodCongr pairLabelEquiv).trans
        ((Fin.consEquiv fun _ => ZMod 2).trans pointEquiv))).symm.trans
    eightPairPointIndex

/-- The three translations of the pairs: `t_s = τ̂_{e_{s+1}}` for `s : Fin 3`, so that
`ℓ(t_s(j)) = ℓ(j) + e_{s+1}`. -/
def pairBasisTranslation (s : Fin 3) : Fin 8 → Fin 8 :=
  pairTranslation (Pi.single s 1)

def binaryCommonCoordinate : (Fin 8 × ZMod 2) ≃ Fin 16 :=
  eightPairPointIndex.trans sixteenPointLabels.symm

theorem binaryCommonTranslationInvolutive : ∀ i j,
    pairBasisTranslation i (pairBasisTranslation i j) = j := by decide

def binaryCommonRegularTranslation (i : Fin 3) : Perm (Fin 8) where
  toFun := pairBasisTranslation i
  invFun := pairBasisTranslation i
  left_inv := binaryCommonTranslationInvolutive i
  right_inv := binaryCommonTranslationInvolutive i

def binaryCommonTranslationTop (i : Fin 4) : Perm (Fin 8) :=
  Fin.cases 1 binaryCommonRegularTranslation i

def binaryCommonTranslationOffset (i : Fin 4) : BinaryEightRows :=
  Fin.cases (fun _ => 1) (fun _ _ => 0) i

private theorem binaryCommonCoordinate_translation : ∀ (i : Fin 4) (j : Fin 8) (b : ZMod 2),
    binaryCommonCoordinate (binaryCommonTranslationTop i j, b + binaryCommonTranslationOffset i j) =
      translate (binaryCommonCoordinate (j,b)) i := by
  decide +kernel

/-- A normalized inner split model supplies the four actual rows used by
both the regular and extraspecial cases. -/
def CyclicBlockCoordinates.HasCommonInnerRows {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) : Prop :=
  ∀ i : Fin 4, ∃ t : T, E.blockPerm t = binaryCommonTranslationTop i ∧
    E.displacement t = binaryCommonTranslationOffset i

namespace CyclicBlockCoordinates

section

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

/-- The common Boolean numbering on the actual outer blocks. -/
def commonInnerLabels : I ≃ Fin 16 := E.coordinateEquiv.symm.trans binaryCommonCoordinate

/-- This is the common monomial as a function on the literal outer blocks. -/
def commonInnerMonomial (b : Fin 16) : I → ZMod 2 :=
  fun i => monomialFunction (digitSet b) (commonInnerLabels E i)

theorem commonInnerMonomial_pairSum (b : Fin 16)
    (hb : digitSet b ∈ commonShearFamily) :
    E.pairSum (commonInnerMonomial E b) = 0 ∨ E.pairSum (commonInnerMonomial E b) = 1 := by
  have hc : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
      (fun j : Fin 8 => monomialFunction (digitSet b) (binaryCommonCoordinate (j,0)) +
        monomialFunction (digitSet b) (binaryCommonCoordinate (j,1))) = 0 ∨
      (fun j : Fin 8 => monomialFunction (digitSet b) (binaryCommonCoordinate (j,0)) +
        monomialFunction (digitSet b) (binaryCommonCoordinate (j,1))) = 1 := by
    decide +kernel
  have h : E.pairSum (commonInnerMonomial E b) = fun j =>
      monomialFunction (digitSet b) (binaryCommonCoordinate (j,0)) +
        monomialFunction (digitSet b) (binaryCommonCoordinate (j,1)) := by
    funext j
    change monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (j,0)))) +
        monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (j,1)))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [h]
  exact hc b hb

end

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
  (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Membership of the common shears and of the four original inner rows
suffices for width six in the original outer action. -/
theorem generated_six_of_common_inner_rows (hrows : E.HasCommonInnerRows)
    (hshears : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
      commonInnerMonomial E b ∈ F.normalSpace F.blockKernel le_rfl)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  let e := commonInnerLabels E
  apply F.generated_six_of_translations_and_shears e _ _ M hM
  · intro i
    obtain ⟨t,ht,ha⟩ := hrows i
    obtain ⟨u,hu⟩ := F.blockPerm.rangeRestrict_surjective t
    have hFn : F.blockPerm u = t.val := congrArg Subtype.val hu
    refine ⟨u⁻¹,?_⟩
    intro j
    rw [inv_inv,hFn]
    apply e.injective
    rw [e.apply_symm_apply]
    generalize he : e.symm j = x
    obtain ⟨⟨b,c⟩, rfl⟩ := E.coordinateEquiv.surjective x
    have hj : e (E.coordinateEquiv (b,c)) = j := by rw [← he, e.apply_symm_apply]
    rw [E.apply_coordinateEquiv, ht, ha, ← hj]
    change binaryCommonCoordinate (E.coordinateEquiv.symm
        (E.coordinateEquiv (binaryCommonTranslationTop i b, c + binaryCommonTranslationOffset i b))) =
      translate (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (b,c)))) i
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact binaryCommonCoordinate_translation i b c
  · intro b hb
    have hs := hshears b hb
    change ∃ k : F.blockKernel, F.displacement k = commonInnerMonomial E b at hs
    obtain ⟨k,hk⟩ := hs
    refine ⟨k,?_⟩
    intro j
    rw [hk]
    exact congrArg (monomialFunction (digitSet b)) (e.apply_symm_apply j)

/-- A full constant layer lifts every common shear as soon as the pair-sum
layer contains the constant vector. -/
theorem generated_six_of_common_inner_full_constant (hrows : E.HasCommonInnerRows)
    (hL : E.pairConstantLayer (F.normalSpace F.blockKernel le_rfl) = ⊤)
    (hS : (1 : BinaryEightRows) ∈ E.pairSumLayer (F.normalSpace F.blockKernel le_rfl))
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  apply F.generated_six_of_common_inner_rows E hrows _ M hM
  intro b hb
  let W := F.normalSpace F.blockKernel le_rfl
  let v := commonInnerMonomial E b
  have hv : E.pairSum v ∈ E.pairSumLayer W := by
    rcases E.commonInnerMonomial_pairSum b hb with hz | ho
    · change E.pairSum (commonInnerMonomial E b) ∈ E.pairSumLayer W
      rw [hz]
      exact (E.pairSumLayer W).zero_mem
    · change E.pairSum (commonInnerMonomial E b) ∈ E.pairSumLayer W
      rwa [ho]
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hv
  have hs : v-w ∈ E.pairSum.ker := LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  rw [E.pairSum_ker_eq_range_pairConstant] at hs
  obtain ⟨a,ha⟩ := hs
  have hA : a ∈ E.pairConstantLayer W := by
    rw [hL]
    exact Submodule.mem_top
  have hA' : v-w ∈ W := ha ▸ hA
  simpa only [sub_add_cancel] using W.add_mem hA' hw

end CyclicBlockCoordinates
end Erdos1162
