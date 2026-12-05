module

public import Erdos1162.BinaryKernelDisplacementRank
public import Erdos1162.RegularPairConfiguration
public import Erdos1162.ExtraspecialPairConfiguration

/-!
# Outer kernel rank bounds from pair displacement rows

For a 2-group `U` with outer pair coordinates and an inner frame on eight blocks, independent
displacement rows bound the ambient normal generation number of a subgroup `B` normal in `U` and
contained in the outer kernel (`outerKernel_normalGen_le_of_pair_rows`). If `B` needs at least four
normal generators, its flip space has the regular or extraspecial parity chart with form `p`, and
the outer top realizes the seven corresponding inner generator permutations and displacements, then
`p = 0` (`regular_outer_parity_form_eq_zero`, `extraspecial_outer_parity_form_eq_zero`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

/-- An independent list of actual displacements bounds the normal rank
of the outer kernel in the inner pair coordinates. -/
theorem outerKernel_normalGen_le_of_pair_rows (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) {d r q m : ℕ}
    (C : (Fin d → ZMod 2) →ₗ[ZMod 2] BinaryPairRows)
    (D : (Fin r → ZMod 2) →ₗ[ZMod 2] BinaryPairRows) (hD : Function.Injective D)
    (hC : (F.normalSpace B hB).map E.pairCoordinates = C.range)
    (tops : Fin q → Perm (Fin 8)) (offsets : Fin q → BinaryEightRows)
    (hActors : ∀ k : Fin q, ∃ t : F.blockPerm.range, E.blockPerm t = tops k ∧ E.displacement t = offsets k)
    (gen : Fin r → Fin q) (basis : Fin r → Fin d)
    (hselected : ∀ j : Fin r,
      binaryPairAffineRow (tops (gen j)) (offsets (gen j)) (C (Pi.single (basis j) 1)) -
        C (Pi.single (basis j) 1) = D (Pi.single j 1))
    (hnum : d ≤ r + m) : normalGenerationNumber B ≤ m := by
  apply F.normalGen_le_of_displacement_rows hU B hB E.pairCoordinates
    E.pairCoordinates_injective D hD _ _ hnum
  · rw [hC]
    simpa only [Module.finrank_pi,Fintype.card_fin] using LinearMap.finrank_range_le C
  · intro j
    have hm : C (Pi.single (basis j) 1) ∈ (F.normalSpace B hB).map E.pairCoordinates := by
      rw [hC]
      exact ⟨_,rfl⟩
    obtain ⟨v,hv,hcoord⟩ := Submodule.mem_map.mp hm
    obtain ⟨t,ht,ha⟩ := hActors (gen j)
    let w : F.normalSpace B hB := ⟨v,hv⟩
    refine ⟨t⁻¹,w,?_⟩
    change E.pairCoordinates (shift (t⁻¹) v - v) = D (Pi.single j 1)
    rw [map_sub, E.pairCoordinates_shift (t⁻¹) (tops (gen j)) (offsets (gen j))
      (by simpa only [inv_inv] using ht) (by simpa only [inv_inv] using ha), hcoord]
    exact hselected j

/-- A regular split parity graph of outer kernel rank four has zero form. -/
theorem regular_outer_parity_form_eq_zero (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (p : Fin 2)
    (hC : (F.normalSpace B hB).map E.pairCoordinates = (RegularPairConfiguration.columnInclusion p).range)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧
        E.displacement t = RegularPairConfiguration.generatorDisplacement k) : p = 0 := by
  by_contra h
  have hp : 0 < p.val := by
    by_contra! hn
    apply h
    apply Fin.ext
    change p.val = 0
    omega
  let q : Fin 1 := ⟨p.val-1, by have := p.isLt; omega⟩
  have hq : q.succ = p := by
    apply Fin.ext
    change (p.val-1)+1 = p.val
    omega
  have hb := F.outerKernel_normalGen_le_of_pair_rows E hU B hB
    (RegularPairConfiguration.columnInclusion q.succ) (RegularPairConfiguration.certificateMap q)
    (RegularPairConfiguration.certificateMap_injective q) (by rwa [hq])
    RegularPairConfiguration.generatorPerm RegularPairConfiguration.generatorDisplacement hActors
    (RegularPairConfiguration.certificateGenerator q) (RegularPairConfiguration.certificateColumn q)
    (RegularPairConfiguration.generatorOperator_columnInclusion_sub q) (m := 3) (by decide)
  omega

/-- An extraspecial split parity graph of outer kernel rank four has zero form. -/
theorem extraspecial_outer_parity_form_eq_zero (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (p : Fin 8)
    (hC : (F.normalSpace B hB).map E.pairCoordinates = (ExtraspecialPairConfiguration.columnInclusion p).range)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧
        E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k) : p = 0 := by
  by_contra h
  have hp : 0 < p.val := by
    by_contra! hn
    apply h
    apply Fin.ext
    change p.val = 0
    omega
  let q : Fin 7 := ⟨p.val-1, by have := p.isLt; omega⟩
  have hq : q.succ = p := by
    apply Fin.ext
    change (p.val-1)+1 = p.val
    omega
  have hb := F.outerKernel_normalGen_le_of_pair_rows E hU B hB
    (ExtraspecialPairConfiguration.columnInclusion q.succ) (ExtraspecialPairConfiguration.certificateMap q)
    (ExtraspecialPairConfiguration.certificateMap_injective q) (by rwa [hq])
    ExtraspecialPairConfiguration.generatorPerm ExtraspecialPairConfiguration.generatorDisplacement hActors
    (ExtraspecialPairConfiguration.certificateGenerator q) (ExtraspecialPairConfiguration.certificateColumn q)
    (ExtraspecialPairConfiguration.generatorOperator_columnInclusion_sub q) (m := 3) (by decide)
  omega

end Erdos1162.CyclicBlockCoordinates
