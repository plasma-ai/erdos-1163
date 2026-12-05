module

public import Erdos1162.QuartetCharacterLayers
public import Erdos1162.ElementaryCompressionDualCapacity
public import Erdos1162.ElementaryConjugationDualCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separating binary characters from induced bounds

Let `U` be transitive with a minimal four-point block having `s` translates. Suppose that for every
subgroup of index `s` in `U` and every two-dimensional binary representation of that subgroup, each
subrepresentation of the induced representation needs at most `n` generators. Then
`quartet_translation_separates_of_induced_bound` gives, for each invariant quotient of the
translation kernel, at most `n` binary characters of that quotient whose `U`-conjugates separate its
points.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

set_option maxHeartbeats 600000 in
/-- Induced binary dual bounds on the actual quartet labels give separating
characters for every invariant quotient of the original translation kernel. -/
theorem quartet_translation_separates_of_induced_bound
    {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4) {n : ℕ}
    (hGen : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
      [FiniteDimensional (ZMod 2) V], ∀ (H : Subgroup U) (τ : Representation (ZMod 2) H V),
        H.index = Nat.card (blockSystem U B) → Module.finrank (ZMod 2) V = 2 →
        SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype τ) n) :
    OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) n := by
  classical
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  -- Write the base group with `B`, as in `φ`: instance search on `φ.ker` does not unfold
  -- the core's `hB.canonicalLabelling.baseBlock`.
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) (inducedGroup U (blockSystem U B))
      (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let e := quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
  let : IsMulCommutative φ.ker := isMulCommutative_iff.mpr fun a b =>
    e.injective ((map_mul e a b).trans ((mul_comm _ _).trans (map_mul e b a).symm))
  have hLocal (a : φ.ker) : a^2 = 1 := by
    apply e.injective
    rw [map_pow,map_one]
    change (2 : ℕ) • (e a).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  have hTop : Function.Surjective fun a : U => (ρ a).right := toInducedGroup_surjective
  let : Module (ZMod 2) (Additive φ.ker) := zmodModule hLocal
  let : FiniteDimensional (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hRank : Module.finrank (ZMod 2) (Additive φ.ker) = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive φ.ker)
    change Nat.card φ.ker = Nat.card (ZMod 2) ^ _ at h
    rw [quartet_pairing_kernel_card (inducedGroup (stabilizer U B) B) hsize, Nat.card_zmod] at h
    exact Nat.pow_right_injective (by decide : 1 < (2:ℕ)) (h.symm.trans (by decide : 4 = 2^2))
  obtain ⟨hComm,hPow⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let := hComm
  let : Module (ZMod 2) (Additive ((WreathProduct.map φ).comp ρ).ker) := zmodModule hPow
  let i := blockSystem.baseBlock U B
  let H := compressionCoordinateStabilizer ρ i
  let σ := elementaryCompressionStabilizerRep ρ φ hLocal i
  have hIndex : H.index = Nat.card (blockSystem U B) := compressionCoordinateStabilizer_index ρ hTop i
  have hRankDual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (Additive φ.ker)) = 2 :=
    Subspace.dual_finrank_eq.trans hRank
  have hDual := elementary_compression_dual_uniform_of_induced_dual ρ φ hρ hTop hLocal hPow i n
    (hGen H σ.dual hIndex hRankDual)
  let K := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' K
  let e₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let e₁ : π.ker ≃* Multiplicative (Additive K) := e₀
  apply separates_of_dual_generators 2 π e₁ (conjRepresentation K 2) id _ hDual
  intro g k
  rw [conjRepresentation_apply_eq_ofMul]
  rfl

/-- info: 'Erdos1162.quartet_translation_separates_of_induced_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_translation_separates_of_induced_bound

end Erdos1162
