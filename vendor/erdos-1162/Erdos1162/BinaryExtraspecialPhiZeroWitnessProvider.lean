module

public import Erdos1162.BinaryAugmentationCard
public import Erdos1162.BinaryExtraspecialK14ActualWitness
import Lean.Elab.Tactic.Omega

/-!
# Orbit witnesses from the extraspecial phi-zero state

Let `U` be a 2-group with outer pair coordinates `F` and inner coordinates on eight blocks whose
zero lifts fill the top, whose top is `finBlock` and whose kernel module is K14. Suppose `B` is
normal in `U`, lies in the outer kernel, needs four ambient normal generators and has flip space
equal to the phi-zero state in physical layer coordinates. Every vector outside that flip space has
three top translates whose pairwise sums lie outside the augmentation of the flip space
(`extraspecial_phi_zero_witness_provider`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBinaryModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Any original normal kernel subgroup of rank four with the literal
extraspecial zero-form state supplies three separated orbit witnesses. -/
theorem extraspecial_phi_zero_witness_provider
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel)
    (hFour : normalGenerationNumber B = 4) (hzero : E.zeroLiftTop = ⊤) (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)
    (hPhi : (F.normalSpace B hB).map (ExtraspecialK14.physicalLayers E) = ExtraspecialK14.state) :
    ∀ v : I → ZMod 2, v ∉ F.normalSpace B hB → ∃ g : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
      shift (g i) v + shift (g j) v ∉ binaryAugmentation F.blockPerm.range (F.normalSpace B hB) := by
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  have hMcard : Nat.card M = 1024 := by
    rw [Nat.card_congr (Submodule.equivMapOfInjective _ (ExtraspecialK14.physicalLayers_injective E) M).toEquiv,
      hPhi, ExtraspecialK14.card_state]
  have hAcard : Nat.card A ≤ 64 := by
    have h := F.card_normalSpace_eq_pow_normalGen_mul_augmentation hU B hB
    change Nat.card M = 2^normalGenerationNumber B * Nat.card A at h
    rw [hMcard, hFour] at h
    omega
  exact ExtraspecialK14.three_orbit_witnesses_of_state E hzero htop hK M hPhi hAcard

end Erdos1162.CyclicBlockCoordinates
