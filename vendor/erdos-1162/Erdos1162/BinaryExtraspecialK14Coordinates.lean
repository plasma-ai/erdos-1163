module

public import Erdos1162.BinaryExtraspecialK14Layers
public import Erdos1162.BinaryRankTenSplitRows
public import Erdos1162.BinaryParityGraphCommonShears
import Mathlib.Tactic

/-!
# Pinned chart for the extraspecial K14 frame

Defines the pinned chart `pinnedToNative`, the coordinate change `pinnedCoordinateMap` and the
extraspecial top `pinnedTop` written in that chart, which contains the three common regular
translations and the seven audited extraspecial generators. In this chart the K14 catalogue module
becomes the three-column sum layer (`k14_map_pinned_sum`), the parity catalogue module becomes the
kernel of the parity map (`parity_map_pinned`), and the inner-kernel rows span the same sum layer.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable section

namespace Erdos1162.ExtraspecialBinaryModule

open Equiv ExtraspecialBlock

/-- The pinned chart mapped into the consecutive-pair native labels. -/
def pinnedToNative : Perm (Fin 8) where
  toFun := ![0, 2, 3, 4, 5, 6, 7, 1]
  invFun := ![0, 7, 1, 2, 3, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

/-- Pull native row functions back onto the pinned chart. -/
def pinnedCoordinateMap : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) pinnedToNative

/-- The native extraspecial group written in the pinned chart. -/
def pinnedTop : Subgroup (Perm (Fin 8)) :=
  finBlock.map (MulAut.conj pinnedToNative.symm).toMonoidHom

private theorem mem_pinnedTop_of_word (g : Perm (Fin 8)) (w : Fin 128)
    (hw : blockWordMask.testBit w.val = true)
    (he : ∀ x : Fin 8, pinnedToNative (g (pinnedToNative.symm x)) = TreeSylowEight.bitAction w x) :
    g ∈ pinnedTop := by
  have hc : MulAut.conj pinnedToNative g ∈ finBlock := by
    apply mem_finBlock_iff_exists_masked_word.mpr
    refine ⟨w, hw, Equiv.ext fun x => ?_⟩
    change pinnedToNative (g (pinnedToNative.symm x)) = TreeSylowEight.action (TreeSylowEight.word w) x
    rw [TreeSylowEight.action_word_eq_bitAction, he]
  refine ⟨MulAut.conj pinnedToNative g, hc, Equiv.ext fun x => ?_⟩
  change pinnedToNative.symm (pinnedToNative (g (pinnedToNative.symm (pinnedToNative x)))) = g x
  simp only [Equiv.symm_apply_apply]

private def regularWords : Fin 3 → Fin 128 := ![120, 30, 41]
private def extraspecialWords : Fin 7 → Fin 128 := ![0, 0, 0, 30, 41, 80, 96]

/-- The three common regular translations belong to the pinned top. -/
theorem common_regularTranslation_mem_pinnedTop (i : Fin 3) :
    binaryCommonRegularTranslation i ∈ pinnedTop := by
  apply mem_pinnedTop_of_word _ (regularWords i)
  · have h : ∀ i : Fin 3, blockWordMask.testBit (regularWords i).val = true := by decide +kernel
    exact h i
  · have h : ∀ (i : Fin 3) (x : Fin 8),
        pinnedToNative (binaryCommonRegularTranslation i (pinnedToNative.symm x)) =
          TreeSylowEight.bitAction (regularWords i) x := by decide +kernel
    exact h i

/-- Each audited extraspecial generator permutation is an actual row. -/
theorem extraspecial_generatorPerm_mem_pinnedTop (i : Fin 7) : ExtraspecialPairConfiguration.generatorPerm i ∈ pinnedTop := by
  apply mem_pinnedTop_of_word _ (extraspecialWords i)
  · have h : ∀ i : Fin 7, blockWordMask.testBit (extraspecialWords i).val = true := by decide +kernel
    exact h i
  · have h : ∀ (i : Fin 7) (x : Fin 8),
        pinnedToNative (ExtraspecialPairConfiguration.generatorPerm i (pinnedToNative.symm x)) =
          TreeSylowEight.bitAction (extraspecialWords i) x := by decide +kernel
    exact h i

private theorem mem_pinned_map (i : Fin 15) (a : BitVec 8) :
    pinnedCoordinateMap (vector a) ∈
      (submoduleOfCodes (moduleBasis i)).map pinnedCoordinateMap.toLinearMap ↔
      inMask (moduleMask i) a = true := by
  rw [Submodule.mem_map, moduleMask, inMask_span, ← mem_submoduleOfCodes]
  constructor
  · rintro ⟨v, hv, he⟩
    have h := pinnedCoordinateMap.injective he
    exact h ▸ hv
  · exact fun ha => ⟨vector a, ha, rfl⟩

private def sumMap : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis

private def sumCoefficients (v : Fin 8 → ZMod 2) : Fin 3 → ZMod 2 := ![v 0, v 5 + v 3, v 3 + v 0]

private theorem sumCoefficients_left : ∀ c : Fin 3 → ZMod 2, sumCoefficients (sumMap c) = c := by
  decide +kernel

private theorem k14_check : ∀ a : Fin 256,
    inMask (moduleMask 5) (BitVec.ofFin a) = true ↔
      sumMap (sumCoefficients (pinnedCoordinateMap (vector (BitVec.ofFin a)))) =
        pinnedCoordinateMap (vector (BitVec.ofFin a)) := by decide +kernel

private theorem parity_check : ∀ a : Fin 256,
    inMask (moduleMask 13) (BitVec.ofFin a) = true ↔
      BinaryParityGraph.parity (pinnedCoordinateMap (vector (BitVec.ofFin a))) = 0 := by
  decide +kernel

/-- The native K14 catalog state is the literal three-column sum layer. -/
theorem k14_map_pinned_sum : (submoduleOfCodes (moduleBasis 5)).map pinnedCoordinateMap.toLinearMap =
    (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range := by
  ext v
  obtain ⟨a, ha⟩ := vector_surjective (pinnedCoordinateMap.symm v)
  have hv : pinnedCoordinateMap (vector a) = v := (congrArg pinnedCoordinateMap ha).trans
    (pinnedCoordinateMap.apply_symm_apply v)
  rw [← hv, mem_pinned_map]
  have h := k14_check a.toFin
  rw [BitVec.ofFin_toFin] at h
  constructor
  · intro ha
    exact ⟨sumCoefficients (pinnedCoordinateMap (vector a)), h.mp ha⟩
  · rintro ⟨c, hc⟩
    apply h.mpr
    change sumMap c = pinnedCoordinateMap (vector a) at hc
    rw [← hc, sumCoefficients_left]

/-- The native parity catalog state becomes the parity constant layer. -/
theorem parity_map_pinned : (submoduleOfCodes (moduleBasis 13)).map pinnedCoordinateMap.toLinearMap =
    BinaryParityGraph.parity.ker := by
  ext v
  obtain ⟨a, ha⟩ := vector_surjective (pinnedCoordinateMap.symm v)
  have hv : pinnedCoordinateMap (vector a) = v := (congrArg pinnedCoordinateMap ha).trans
    (pinnedCoordinateMap.apply_symm_apply v)
  rw [← hv, mem_pinned_map, LinearMap.mem_ker]
  have h := parity_check a.toFin
  simpa only [BitVec.ofFin_toFin] using h

/-- In the pinned chart the inner-kernel rows span the audited pair-sum layer. -/
theorem pinned_innerKernel_eq_sum_range : BinaryRankTenSplitRows.Extraspecial.innerKernel =
    (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range := by
  let innerMap := linearMapOfCodes 8 (![135, 102, 30] : Fin 3 → ℕ)
  change innerMap.range = sumMap.range
  have hInner : ∀ c : Fin 3 → ZMod 2,
      sumMap (sumCoefficients (innerMap c)) = innerMap c := by decide +kernel
  have hSum : ∀ c : Fin 3 → ZMod 2,
      innerMap ![c 0, c 0 + c 1 + c 2, c 0 + c 2] = sumMap c := by decide +kernel
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact ⟨sumCoefficients (innerMap c), hInner c⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, hSum c⟩

end Erdos1162.ExtraspecialBinaryModule
