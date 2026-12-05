module

public import Erdos1162.QuartetTernaryChart
public import Erdos1162.ElementaryCompressionDualCapacity
public import Erdos1162.ElementaryConjugationDualCount
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# Separating ternary characters from induced bounds

Let `U` be transitive with a minimal four-point block having `s` translates, and let `R` be the
quotient by its translation kernel. Suppose that for every subgroup of index `s` in `R` and every
one-dimensional ternary representation of that subgroup, each subrepresentation of the induced
representation needs at most `n` generators. Then `quartet_ternary_separates_of_induced_bound` gives
each invariant quotient of the sign-compression kernel of `R` at most `n` ternary characters whose
conjugates separate points.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

set_option maxHeartbeats 600000 in
/-- Induced ternary dual bounds on the original block labels give separating
characters for the pairing quotient's actual sign compression. -/
theorem quartet_ternary_separates_of_induced_bound
    {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4) {n : ℕ}
    (hGen : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
      [FiniteDimensional (ZMod 3) V], ∀ (H : Subgroup (U ⧸ quartetTranslationKernel U hB hsize))
        (τ : Representation (ZMod 3) H V), H.index = Nat.card (blockSystem U B) →
        Module.finrank (ZMod 3) V = 1 →
        SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype τ) n) :
    OrbitFibre.SeparatesKernelQuotients
      (QuotientGroup.mk' ((WreathProduct.map
        (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
          (quartetPairingWreath U hB hsize)).ker)
      (Multiplicative (ZMod 3)) n := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let φ := Perm.sign.comp L.subtype
  let e := quartetTernaryKernelEquiv L (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize)
  let : IsMulCommutative φ.ker := isMulCommutative_iff.mpr fun a b =>
    e.injective ((map_mul e a b).trans ((mul_comm _ _).trans (map_mul e b a).symm))
  have hLocal (a : φ.ker) : a^3 = 1 := by
    apply e.injective
    rw [map_pow,map_one]
    change (3 : ℕ) • (e a).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  have hρ := quartetPairingWreath_injective U hB hsize
  have hTop : Function.Surjective fun a : R => (ρ a).right := by
    intro a
    obtain ⟨g,hg⟩ := toInducedGroup_surjective a
    exact ⟨QuotientGroup.mk' _ g,hg⟩
  let : Module (ZMod 3) (Additive φ.ker) := zmodModule hLocal
  let : FiniteDimensional (ZMod 3) (Additive φ.ker) := Module.Finite.of_finite
  have hRank : Module.finrank (ZMod 3) (Additive φ.ker) = 1 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := Additive φ.ker)
    change Nat.card φ.ker = Nat.card (ZMod 3)^_ at h
    rw [show Nat.card φ.ker = 3 from quartet_pairing_sign_kernel_card_three L
      (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize),Nat.card_zmod] at h
    exact Nat.pow_right_injective (by decide : 1 < (3:ℕ)) (h.symm.trans (by decide : 3 = 3^1))
  obtain ⟨hComm,hPow⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let := hComm
  let : Module (ZMod 3) (Additive ((WreathProduct.map φ).comp ρ).ker) := zmodModule hPow
  let i := blockSystem.baseBlock U B
  let H := compressionCoordinateStabilizer ρ i
  let τ := elementaryCompressionStabilizerRep ρ φ hLocal i
  have hIndex : H.index = Nat.card (blockSystem U B) := compressionCoordinateStabilizer_index ρ hTop i
  have hRankDual : Module.finrank (ZMod 3) (Module.Dual (ZMod 3) (Additive φ.ker)) = 1 :=
    Subspace.dual_finrank_eq.trans hRank
  have hDual := elementary_compression_dual_uniform_of_induced_dual ρ φ hρ hTop hLocal hPow i n
    (hGen H τ.dual hIndex hRankDual)
  let N := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' N
  let e₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)
  let e₁ : π.ker ≃* Multiplicative (Additive N) := e₀
  apply separates_of_dual_generators 3 π e₁ (conjRepresentation N 3) id _ hDual
  intro g k
  -- `rw` exceeds the heartbeat limit on this goal over the double quotient; `simp only` does not.
  simp only [conjRepresentation_apply_eq_ofMul]
  rfl

end Erdos1162

/-- info: 'Erdos1162.quartet_ternary_separates_of_induced_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.quartet_ternary_separates_of_induced_bound
