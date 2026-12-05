module

public import Erdos1162.QuartetTranslationDual

/-!
# Self-centralizing quartet translation kernel

Let `U` be a transitive permutation group with a minimal block of size four and quartet translation
kernel `K`. If `quartetTranslationCoordinates` is surjective,
`full_quartet_klein_kernel_self_centralizing` shows that every element of `U` commuting with every
element of `K` belongs to `K`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- If every translation tuple occurs, an element centralizing all translations
fixes each block and has trivial local pairing action. -/
theorem full_quartet_klein_kernel_self_centralizing
    (hfull : Function.Surjective (quartetTranslationCoordinates U hB hsize)) :
    ∀ a : U, (∀ v ∈ quartetTranslationKernel U hB hsize, a * v = v * a) →
      a ∈ quartetTranslationKernel U hB hsize := by
  classical
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let c := quartetTranslationCoordinates U hB hsize
  intro a ha
  have hfix (i : blockSystem U B) (v : blockSystem U B → QuartetBinaryPlane) :
      v i = quartetPairingRepresentation (φ ((ρ a).left i)).val (v ((ρ a).right⁻¹ • i)) := by
    obtain ⟨k, hk⟩ := hfull (Multiplicative.ofAdd v)
    have hv : (c k).toAdd = v := congrArg Multiplicative.toAdd hk
    have hc : MulAut.conjNormal a k = k := by
      apply Subtype.ext
      change a * k.val * a⁻¹ = k.val
      rw [ha k.val k.property, mul_assoc, mul_inv_cancel, mul_one]
    have he := quartet_original_kernel_coordinate_conj U hB hsize a i k
    change (c (MulAut.conjNormal a k)).toAdd i =
      quartetPairingRepresentation (φ ((ρ a).left i)).val
        ((c k).toAdd ((ρ a).right⁻¹ • i)) at he
    rw [hc, hv] at he
    exact he
  have hfixTop (i : blockSystem U B) : (ρ a).right⁻¹ • i = i := by
    by_contra hi
    have he : (fun _ : Fin 2 => (1 : ZMod 2)) = (0 : QuartetBinaryPlane) := by
      have h := hfix i (fun j => if j = i then fun _ => 1 else 0)
      rwa [ite_eq_left rfl, ite_eq_right hi, map_zero] at h
    exact one_ne_zero (congrFun he (0 : Fin 2))
  have htop : (ρ a).right = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change (ρ a).right • i = i
    exact (congrArg (fun j : blockSystem U B => (ρ a).right • j) (hfixTop i).symm).trans
      (smul_inv_smul (ρ a).right i)
  change ρ a ∈ (WreathProduct.map φ).ker
  apply mem_ker_map.mpr
  refine ⟨htop, ?_⟩
  intro i
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  change (φ ((ρ a).left i)).val = (1 : Perm (Fin 3))
  apply quartetPairingRepresentation_injective
  rw [map_one]
  apply LinearMap.ext
  intro v
  change quartetPairingRepresentation (φ ((ρ a).left i)).val v = v
  exact (hfix i (fun _ => v)).symm

/-- info: 'Erdos1162.full_quartet_klein_kernel_self_centralizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_quartet_klein_kernel_self_centralizing

end Erdos1162
