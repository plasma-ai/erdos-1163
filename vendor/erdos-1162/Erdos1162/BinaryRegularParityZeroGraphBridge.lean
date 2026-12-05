module

public import Erdos1162.RegularPairConfiguration
public import Erdos1162.ExtraspecialPairConfiguration
public import Erdos1162.BinaryRegularParityZeroOrbitWitness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parity-zero graph columns and the orbit-test state

`columnInclusion_zero_range_eq_state` shows that the columns of the parity-zero graph, the range of
`RegularPairConfiguration.columnInclusion 0`, span exactly the parity-zero state `state` of the
orbit test. The inclusion is checked on basis vectors, and equality follows by comparing dimensions.
-/

public section

set_option autoImplicit false

namespace Erdos1162.BinaryRegularParityZeroGraphBridge.Regular

open BinaryRegularParityZeroOrbitWitness (projection projection_section sectionMap state)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem graphProjection_single : ∀ j : Fin 8,
    projection (digitVector 16 (RegularPairConfiguration.columnCode 0 j)) = 0 := by
  decide +kernel

private theorem graph_ext_on_basis
    {f g : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2)}
    (h : ∀ j, f (Pi.single j 1) = g (Pi.single j 1)) : f = g := by
  apply LinearMap.pi_ext
  intro j a
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
  · simp
  · exact h j

private theorem graphInclude_range_le_state : (RegularPairConfiguration.columnInclusion 0).range ≤ state := by
  have h : projection.comp (RegularPairConfiguration.columnInclusion 0) = 0 := by
    apply graph_ext_on_basis
    intro j
    change projection (linearMapOfCodes 16 (RegularPairConfiguration.columnCode 0) (Pi.single j 1)) = 0
    rw [linearMapOfCodes_single]
    exact graphProjection_single j
  rintro v ⟨c,rfl⟩
  exact DFunLike.congr_fun h c

/-- The columns of the parity-zero graph, the range of the column inclusion of form zero, span
exactly the parity-zero state `state` of the orbit test. -/
theorem columnInclusion_zero_range_eq_state : (RegularPairConfiguration.columnInclusion 0).range = state := by
  apply Submodule.eq_of_le_of_finrank_le graphInclude_range_le_state
  have hsurj : Function.Surjective projection :=
    fun c => ⟨sectionMap c,projection_section c⟩
  have hdim := projection.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  simp only [Module.finrank_pi, Fintype.card_fin] at hdim
  rw [LinearMap.finrank_range_of_inj (RegularPairConfiguration.columnInclusion_injective 0),
    Module.finrank_pi, Fintype.card_fin]
  change Module.finrank (ZMod 2) projection.ker ≤ 8
  omega

/-- info: 'Erdos1162.BinaryRegularParityZeroGraphBridge.Regular.columnInclusion_zero_range_eq_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms columnInclusion_zero_range_eq_state

end Erdos1162.BinaryRegularParityZeroGraphBridge.Regular
