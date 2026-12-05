module

public import Erdos1162.BinaryKernelAugmentation
import Mathlib.FieldTheory.Finiteness

/-!
# Normal rank of binary kernel subgroups as a codimension

For a 2-group `U` with pair coordinates and a normal subgroup `B` of `U` contained in the block
kernel, `normalGenerationNumber B` plus the dimension of the augmentation of its flip space equals
the dimension of the flip space (`normalGen_add_finrank_augmentation`). Consequently, if the flip
space has dimension at most `d` in some injective linear coordinates and translate differences
supply `r` independent rows, then `normalGenerationNumber B ≤ m` whenever `d ≤ r + m`
(`normalGen_le_of_displacement_rows`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I)

/-- The normal rank of an actual binary kernel subgroup is the codimension
of its displacement subspace under the literal block action. -/
theorem normalGen_add_finrank_augmentation (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)) =
      Module.finrank (ZMod 2) (F.normalSpace B hB) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := relativeBurnsideDenominator B
  let hD : D ≤ F.blockKernel := (relativeBurnsideDenominator_le B).trans hB
  have hn := D.relIndex_mul_card B
  rw [inf_of_le_left (relativeBurnsideDenominator_le B),
    relativeBurnside_relIndex_eq_pow_normalGen hU B, ← F.card_normalSpace_eq B hB,
    ← F.card_normalSpace_eq D hD, F.normalSpace_relativeDenominator_eq_augmentation B hB] at hn
  have hc : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)
        (V := binaryAugmentation F.blockPerm.range (F.normalSpace B hB)),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F.normalSpace B hB), hc, ← pow_add] at hn
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hn

/-- Independent displacement rows reduce the normal-generator bound by
their number in any linear coordinates on the actual block module. -/
theorem normalGen_le_of_displacement_rows (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (C : (I → ZMod 2) →ₗ[ZMod 2] V) (hC : Function.Injective C)
    {r d m : ℕ} (D : (Fin r → ZMod 2) →ₗ[ZMod 2] V) (hD : Function.Injective D)
    (hW : Module.finrank (ZMod 2) ((F.normalSpace B hB).map C) ≤ d)
    (hrows : ∀ j : Fin r, ∃ (g : F.blockPerm.range) (v : F.normalSpace B hB),
      C (shift g v.val - v.val) = D (Pi.single j 1))
    (hnum : d ≤ r + m) : normalGenerationNumber B ≤ m := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range W
  have hrel : D.range ≤ A.map C := by
    rintro _ ⟨x,rfl⟩
    rw [pi_eq_sum_univ' x, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    obtain ⟨g,v,h⟩ := hrows j
    refine Submodule.mem_map.mpr ⟨shift g v.val - v.val, ?_, h⟩
    have he : shift g v.val - v.val = shift g v.val + v.val := by
      funext i
      exact CharTwo.sub_eq_add _ _
    rw [he]
    exact Submodule.subset_span ⟨(g,v),rfl⟩
  have hdim := Submodule.finrank_mono hrel
  have hA : Module.finrank (ZMod 2) (A.map C) = Module.finrank (ZMod 2) A :=
    (Submodule.equivMapOfInjective C hC A).finrank_eq.symm
  have hR : Module.finrank (ZMod 2) D.range = r := by
    rw [← (LinearEquiv.ofInjective D hD).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hW' : Module.finrank (ZMod 2) W ≤ d :=
    (Submodule.equivMapOfInjective C hC W).finrank_eq.le.trans hW
  have ha := F.normalGen_add_finrank_augmentation hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) W at ha
  rw [hR,hA] at hdim
  omega

end Erdos1162.CyclicBlockCoordinates
