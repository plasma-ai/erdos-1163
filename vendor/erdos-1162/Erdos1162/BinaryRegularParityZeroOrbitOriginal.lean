module

public import Erdos1162.BinaryRankTenSplitRows
public import Erdos1162.BinaryRegularParityZeroOrbitWitness

/-!
# Three orbit witnesses for actual regular parity-zero groups

For a permutation group `T` with cyclic coordinates on eight pairs, assume its zero lifts reach the
entire block group, its block group contains the three common regular translations, and its
block-kernel normal space contains the regular inner kernel. For every vector outside the
parity-zero state in pair coordinates, `exists_actual_parity_zero_three_orbit_witnesses` gives three
elements of `T` whose translates of the vector have pairwise sums outside the radical in those
coordinates.
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration
open BinaryRegularParityZeroOrbitWitness (act exists_three_rows state radical)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem orbit_top_cases : ∀ r : Fin 7,
    BinaryRegularParityZeroOrbitWitness.top r = 1 ∨
      BinaryRegularParityZeroOrbitWitness.top r = binaryCommonRegularTranslation 0 ∨
      BinaryRegularParityZeroOrbitWitness.top r = binaryCommonRegularTranslation 1 * binaryCommonRegularTranslation 2 := by
  decide +kernel

private theorem orbit_offset_preimages : ∀ r : Fin 7, ∃ v : Fin 4 → ZMod 2,
    linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) v = BinaryRegularParityZeroOrbitWitness.offset r := by
  decide +kernel

/-- An original vector outside the parity-zero state has three distinct
original orbit values modulo the regular split radical. -/
theorem exists_actual_parity_zero_three_orbit_witnesses {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3, binaryCommonRegularTranslation i ∈ E.blockPerm.range)
    (hK : BinaryRankTenSplitRows.Regular.innerKernel ≤ E.normalSpace E.blockKernel le_rfl)
    (v : I → ZMod 2) (hv : E.pairCoordinates v ∉ state) :
    ∃ g : Fin 3 → T, ∀ i j : Fin 3, i ≠ j →
      E.pairCoordinates (shift (g i) v + shift (g j) v) ∉ radical := by
  obtain ⟨r,hr⟩ := exists_three_rows (E.pairCoordinates v) hv
  have hLift (k : Fin 7) : ∃ g : T,
      E.blockPerm g⁻¹ = BinaryRegularParityZeroOrbitWitness.top k ∧
        E.displacement g⁻¹ = BinaryRegularParityZeroOrbitWitness.offset k := by
    have ht : BinaryRegularParityZeroOrbitWitness.top k ∈ E.blockPerm.range := by
      rcases orbit_top_cases k with h | h | h
      · exact h.symm ▸ E.blockPerm.range.one_mem
      · exact h.symm ▸ hreg 0
      · exact h.symm ▸ E.blockPerm.range.mul_mem (hreg 1) (hreg 2)
    obtain ⟨g,hg,ha⟩ := E.exists_with_top_offset_of_zeroLiftTop hzero _ ht _
      (hK (orbit_offset_preimages k))
    exact ⟨g⁻¹, by simpa only [inv_inv] using hg, by simpa only [inv_inv] using ha⟩
  choose g hg ha using hLift
  have hshift (k : Fin 7) : E.pairCoordinates (shift (g k) v) = act k (E.pairCoordinates v) :=
    E.pairCoordinates_shift (g k) _ _ (hg k) (ha k) v
  refine ⟨fun i => g (r i), ?_⟩
  intro i j hij
  simpa only [map_add, hshift] using hr i j hij

/-- info: 'Erdos1162.CyclicBlockCoordinates.exists_actual_parity_zero_three_orbit_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actual_parity_zero_three_orbit_witnesses

end Erdos1162.CyclicBlockCoordinates
