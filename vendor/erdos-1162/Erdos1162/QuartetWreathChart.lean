module

public import Erdos1162.QuartetCubicWreathCore

/-!
# Pairing-compressed wreath chart of quartet actions

For transitive `U` with a minimal four-point block, `quartetPairingWreath` embeds the quotient of
`U` by the kernel of the local pairing compression into a wreath product. The quotient acts
transitively on the blocks, and a nontrivial cubic core acts transitively on the nonzero local dual
vectors at each block (`quartetPairingWreath_cubic_dual_orbit`). The translation-kernel coordinates
intertwine conjugation by `U` with the compressed wreath action
(`quartet_original_kernel_coordinate_conj`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- Compress the actual minimal-block wreath embedding by the local pairing action. -/
noncomputable def quartetPairingWreath :=
  QuotientGroup.kerLift ((WreathProduct.map
    (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict).comp
      (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)))

theorem quartetPairingWreath_injective : Function.Injective (quartetPairingWreath U hB hsize) :=
  QuotientGroup.kerLift_injective _

/-- The actual quotient still acts transitively on the original block labels. -/
theorem quartetPairingWreath_top_transitive (i j : blockSystem U B) :
    ∃ a, ((quartetPairingWreath U hB hsize) a).right • i = j := by
  obtain ⟨a,ha⟩ := exists_smul_eq U i j
  refine ⟨QuotientGroup.mk' _ a,?_⟩
  change a • i = j
  exact ha

/-- The nontrivial cubic core of the actual compressed quotient acts
transitively on the nonzero local dual vectors at each original block. -/
theorem quartetPairingWreath_cubic_dual_orbit (i : blockSystem U B) :
    let ρ := quartetPairingWreath U hB hsize
    let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
    quartetCubicCore ρ f ≠ ⊥ →
      ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane, v ≠ 0 ∧
        ∀ z : Module.Dual (ZMod 2) QuartetBinaryPlane, z ≠ 0 →
          ∃ a : quartetCubicCore ρ f,
            quartetPairingRepresentation.dual (f (quartetCubicCoordinate ρ f i a)) v = z :=
  fun hN => quartet_cubic_core_local_dual_orbit _ _ (quartetPairingWreath_injective U hB hsize)
    Subtype.val_injective (quartetPairingWreath_top_transitive U hB hsize) hN i

/-- The literal translation-kernel coordinates intertwine conjugation with
the action of the pairing-compressed wreath product. -/
theorem quartet_original_kernel_coordinate_conj (a : U) (i : blockSystem U B) :
    letI : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
    let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
    let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
    let ψ := quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
    ∀ k : ((WreathProduct.map φ).comp ρ).ker,
      (ψ (WreathProduct.kernelCoordinate ρ φ i (MulAut.conjNormal a k))).toAdd =
        quartetPairingRepresentation ((φ ((ρ a).left i)).val)
          (ψ (WreathProduct.kernelCoordinate ρ φ ((ρ a).right⁻¹ • i) k)).toAdd := by
  dsimp only
  intro k
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let c := WreathProduct.kernelCoordinate ρ φ
  have htop : (ρ k.val).right = 1 := (mem_ker_map_comp.mp k.property).1
  have hconj : c i (MulAut.conjNormal a k) =
      MulAut.conjNormal (H := φ.ker) ((ρ a).left i) (c ((ρ a).right⁻¹ • i) k) := by
    apply Subtype.ext
    change (ρ (a*k.val*a⁻¹)).left i =
      (ρ a).left i * (ρ k.val).left ((ρ a).right⁻¹ • i) * ((ρ a).left i)⁻¹
    simp only [map_mul, map_inv, mul_left_apply, SemidirectProduct.mul_right, inv_left_apply,
      htop, mul_one, smul_inv_smul]
  change (quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
      (c i (MulAut.conjNormal a k))).toAdd =
    quartetPairingRepresentation ((φ ((ρ a).left i)).val)
      (quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
        (c ((ρ a).right⁻¹ • i) k)).toAdd
  rw [hconj]
  exact quartetPairingKernelBinaryEquiv_conj (inducedGroup (stabilizer U B) B) hsize
    ((ρ a).left i) (c ((ρ a).right⁻¹ • i) k)

/-- info: 'Erdos1162.quartetPairingWreath_cubic_dual_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartetPairingWreath_cubic_dual_orbit

/-- info: 'Erdos1162.quartet_original_kernel_coordinate_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_original_kernel_coordinate_conj

end Erdos1162
