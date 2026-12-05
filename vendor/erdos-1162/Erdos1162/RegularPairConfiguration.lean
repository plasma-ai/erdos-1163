module

public import Erdos1162.BinaryEightPairCoordinates
public import Erdos1162.PairLabels
public import Erdos1162.ParityGraphs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The regular configuration on the eight pairs

The regular configuration consists of the regular elementary abelian group
`Q = {τ̂_w : w ∈ 𝔽₂³}` of order `8` on the eight pairs, the displacement space `W` of the affine
functions `y ↦ c₀ + c₁ y₁ + c₂ y₂ + c₃ y₃` read on the pairs, invariant under `Q`, and the
pair-sum basis `s₀ = 𝟙`, the constant vector with all entries `1`.

The generator list pairs the identity with the basis `𝟙, ŷ₁, ŷ₂, ŷ₃` of `W` and the zero
displacement with the generators `τ̂_{e₁}, τ̂_{e₂}, τ̂_{e₃}` of `Q`; the operator of generator `k`
is the pair operator `A_k = A(σ_k, a_k)` (`binaryPairAffineRow`) on the pair-coordinate space
`P = 𝔽₂¹⁶`. The forms are `φ = ν₁(p)` for `p < 2`, with column codes and column inclusions
`C_p : 𝔽₂⁸ → P` onto the parity graphs `Γ_φ`.

The displacement certificate: for the form `φ = 1`, five generator indices `k_j` and column
indices `b_j` such that the vectors `A_{k_j} c_{b_j} - c_{b_j}` are linearly independent, given as
the values `D(1_j)` of an injective linear map `D : 𝔽₂⁵ → P`. Injectivity is certified by a left
inverse checked by evaluation.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.RegularPairConfiguration

/-! ### The group, the displacement space and the pair-sum basis -/

/-- The group `Q = {τ̂_w : w ∈ 𝔽₂³}` of the regular configuration: the translations of `𝔽₂³` read
on the pairs, a regular elementary abelian group of order `8`. -/
def pairGroup : Subgroup (Perm (Fin 8)) where
  carrier := Set.range pairTranslation
  mul_mem' := by
    rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w + w', pairTranslation_add w w'⟩
  one_mem' := ⟨0, pairTranslation_zero⟩
  inv_mem' := by
    rintro _ ⟨w, rfl⟩
    exact ⟨-w, pairTranslation_neg w⟩

/-- `σ ∈ Q` exactly when `σ = τ̂_w` for some `w ∈ 𝔽₂³`. -/
theorem mem_pairGroup {σ : Perm (Fin 8)} : σ ∈ pairGroup ↔ ∃ w, pairTranslation w = σ :=
  Iff.rfl

/-- The displacement space `W` of the regular configuration: the affine functions
`f(y) = c₀ + c₁ y₁ + c₂ y₂ + c₃ y₃` read on the pairs, of dimension `4`. -/
def displacementSpace : Submodule (ZMod 2) (Fin 8 → ZMod 2) where
  carrier := {a | ∃ c₀ c₁ c₂ c₃ : ZMod 2,
    ∀ j, a j = c₀ + c₁ * pairLabel j 0 + c₂ * pairLabel j 1 + c₃ * pairLabel j 2}
  add_mem' := by
    rintro a a' ⟨c₀, c₁, c₂, c₃, ha⟩ ⟨c₀', c₁', c₂', c₃', ha'⟩
    refine ⟨c₀ + c₀', c₁ + c₁', c₂ + c₂', c₃ + c₃', fun j => ?_⟩
    rw [Pi.add_apply, ha, ha']
    ring
  zero_mem' := ⟨0, 0, 0, 0, fun j => by simp⟩
  smul_mem' := by
    rintro c a ⟨c₀, c₁, c₂, c₃, ha⟩
    refine ⟨c * c₀, c * c₁, c * c₂, c * c₃, fun j => ?_⟩
    rw [Pi.smul_apply, ha, smul_eq_mul]
    ring

/-- `a ∈ W` exactly when `a(j) = c₀ + c₁ ℓ(j)₁ + c₂ ℓ(j)₂ + c₃ ℓ(j)₃` for some coefficients. -/
theorem mem_displacementSpace {a : Fin 8 → ZMod 2} :
    a ∈ displacementSpace ↔ ∃ c₀ c₁ c₂ c₃ : ZMod 2,
      ∀ j, a j = c₀ + c₁ * pairLabel j 0 + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 :=
  Iff.rfl

/-- `W` is invariant under `Q` permuting coordinates: `a ∘ σ ∈ W` for `σ ∈ Q` and `a ∈ W`. -/
theorem comp_mem_displacementSpace {σ : Perm (Fin 8)} (hσ : σ ∈ pairGroup)
    {a : Fin 8 → ZMod 2} (ha : a ∈ displacementSpace) : a ∘ σ ∈ displacementSpace := by
  obtain ⟨w, rfl⟩ := hσ
  obtain ⟨c₀, c₁, c₂, c₃, ha⟩ := ha
  refine ⟨c₀ + c₁ * w 0 + c₂ * w 1 + c₃ * w 2, c₁, c₂, c₃, fun j => ?_⟩
  rw [Function.comp_apply, ha, pairLabel_pairTranslation]
  simp only [Pi.add_apply]
  ring

/-- The pair-sum basis of the regular configuration: the single vector `s₀ = 𝟙`. -/
def pairSumBasis : Fin 1 → Fin 8 → ZMod 2 :=
  ![fun _ => 1]

/-- The pair-sum basis `𝟙` is linearly independent. -/
theorem linearIndependent_pairSumBasis : LinearIndependent (ZMod 2) pairSumBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg 0
  fin_cases i
  simpa [pairSumBasis] using h

/-! ### The generator list -/

/-- The permutations `σ_k` of the generator list: the identity for `k < 4`, then
`τ̂_{e₁}, τ̂_{e₂}, τ̂_{e₃}`. -/
def generatorPerm : Fin 7 → Perm (Fin 8) :=
  ![1, 1, 1, 1, pairTranslation (Pi.single 0 1), pairTranslation (Pi.single 1 1),
    pairTranslation (Pi.single 2 1)]

/-- The displacements `a_k` of the generator list: the basis `𝟙, ŷ₁, ŷ₂, ŷ₃` of `W` for `k < 4`,
then `0`. -/
def generatorDisplacement : Fin 7 → Fin 8 → ZMod 2 :=
  ![fun _ => 1, labelCoordinate 0, labelCoordinate 1, labelCoordinate 2, 0, 0, 0]

/-- The operator `A_k = A(σ_k, a_k)` of generator `k`: the pair operator
`binaryPairAffineRow σ_k a_k`. -/
def generatorOperator (k : Fin 7) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  binaryPairAffineRow (generatorPerm k) (generatorDisplacement k)

/-- Every `σ_k` lies in `Q`. -/
theorem generatorPerm_mem_pairGroup (k : Fin 7) : generatorPerm k ∈ pairGroup := by
  fin_cases k
  · exact pairGroup.one_mem
  · exact pairGroup.one_mem
  · exact pairGroup.one_mem
  · exact pairGroup.one_mem
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Every `a_k` lies in `W`. -/
theorem generatorDisplacement_mem_displacementSpace (k : Fin 7) :
    generatorDisplacement k ∈ displacementSpace := by
  have h : ∀ k : Fin 7, ∃ c₀ c₁ c₂ c₃ : ZMod 2, ∀ j, generatorDisplacement k j =
      c₀ + c₁ * pairLabel j 0 + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 := by
    decide +kernel
  exact h k

/-! ### Column codes and column inclusions -/

/-- The column codes of the regular configuration: `columnCode p b` is the code of the standard
column `b` of the parity graph of the form `ν₁(p)`. -/
def columnCode : Fin 2 → Fin 8 → ℕ :=
  ![![65280, 129, 65, 33, 17, 9, 5, 3], ![65281, 129, 65, 33, 17, 9, 5, 3]]

/-- The digit vector of `columnCode p b` is the standard column `b` of `Γ_{ν₁(p)}`. -/
theorem digitVector_columnCode : ∀ (p : Fin 2) (b : Fin 8),
    digitVector 16 (columnCode p b) = parityGraphColumn pairSumBasis (digitVector 1 p) b := by
  decide +kernel

/-- The column inclusion `C_p : 𝔽₂⁸ → P`, the linear map given by the column codes of `p`. -/
def columnInclusion (p : Fin 2) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  linearMapOfCodes 16 (columnCode p)

/-- `C_p(1_b)` is the standard column `b` of `Γ_{ν₁(p)}`. -/
theorem columnInclusion_single (p : Fin 2) (b : Fin 8) :
    columnInclusion p (Pi.single b 1) = parityGraphColumn pairSumBasis (digitVector 1 p) b := by
  rw [columnInclusion, linearMapOfCodes_single, digitVector_columnCode]

/-- The range of `C_p` is the parity graph `Γ_{ν₁(p)}`. -/
theorem range_columnInclusion (p : Fin 2) :
    LinearMap.range (columnInclusion p) = parityGraph pairSumBasis (digitVector 1 p) := by
  rw [columnInclusion, range_linearMapOfCodes, ← span_range_parityGraphColumn]
  exact congrArg _ (congrArg Set.range (funext (digitVector_columnCode p)))

/-- `C_p` is injective. -/
theorem columnInclusion_injective (p : Fin 2) : Function.Injective (columnInclusion p) := by
  rw [columnInclusion, linearMapOfCodes_injective_iff, funext (digitVector_columnCode p)]
  exact linearIndependent_parityGraphColumn linearIndependent_pairSumBasis _

/-! ### The displacement certificate -/

/-- The generator indices `k_j` of the certificate for the form number `q + 1`. -/
def certificateGenerator : Fin 1 → Fin 5 → Fin 7 :=
  ![![0, 1, 2, 3, 4]]

/-- The column indices `b_j` of the certificate for the form number `q + 1`. -/
def certificateColumn : Fin 1 → Fin 5 → Fin 8 :=
  ![![0, 0, 0, 0, 0]]

/-- The codes of the vectors `A_{k_j} c_{b_j} - c_{b_j}` of the certificate for the form number
`q + 1`. -/
def certificateCode : Fin 1 → Fin 5 → ℕ :=
  ![![255, 170, 102, 120, 129]]

/-- The map `D_q : 𝔽₂⁵ → P` of the certificate for the form number `q + 1`, given by its codes. -/
def certificateMap (q : Fin 1) : (Fin 5 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  linearMapOfCodes 16 (certificateCode q)

/-- The codes of a left inverse `L_q : P → 𝔽₂⁵` of `D_q`. -/
private def certificateLeftInverseCode : Fin 1 → Fin 16 → ℕ :=
  ![![16, 10, 19, 21, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `L_q(D_q(1_j)) = 1_j`. -/
private theorem certificateLeftInverse_apply : ∀ (q : Fin 1) (j : Fin 5),
    linearMapOfCodes 5 (certificateLeftInverseCode q) (digitVector 16 (certificateCode q j)) =
      Pi.single j 1 := by
  decide +kernel

/-- `D_q` is injective. -/
theorem certificateMap_injective (q : Fin 1) : Function.Injective (certificateMap q) :=
  linearMapOfCodes_injective_of_apply_digitVector 16 _ _ (certificateLeftInverse_apply q)

/-- The certificate identity `A_{k_j}(C_p(1_{b_j})) - C_p(1_{b_j}) = D_q(1_j)` for `p = q + 1`. -/
theorem generatorOperator_columnInclusion_sub : ∀ (q : Fin 1) (j : Fin 5),
    generatorOperator (certificateGenerator q j)
        (columnInclusion q.succ (Pi.single (certificateColumn q j) 1)) -
      columnInclusion q.succ (Pi.single (certificateColumn q j) 1) =
      certificateMap q (Pi.single j 1) := by
  decide +kernel

/-- The displacement certificate in data form: for the form number `p = q + 1` there are an
injective linear map `D : 𝔽₂⁵ → P`, generator indices `k_j` and column indices `b_j` with
`A_{k_j}(C_p(1_{b_j})) - C_p(1_{b_j}) = D(1_j)` for every `j`. -/
theorem exists_displacementCertificate (q : Fin 1) :
    ∃ D : (Fin 5 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2, Function.Injective D ∧
      ∃ (k : Fin 5 → Fin 7) (b : Fin 5 → Fin 8), ∀ j,
        generatorOperator (k j) (columnInclusion q.succ (Pi.single (b j) 1)) -
          columnInclusion q.succ (Pi.single (b j) 1) = D (Pi.single j 1) :=
  ⟨certificateMap q, certificateMap_injective q, certificateGenerator q, certificateColumn q,
    generatorOperator_columnInclusion_sub q⟩

/-- The displacement certificate of the regular configuration: for the form `φ ≠ 0` (that is,
`φ = 1`) with standard columns `c_b` of `Γ_φ`, there are generator indices `k_j` and column
indices `b_j`, for `j < 5`, such that the five vectors `A_{k_j} c_{b_j} - c_{b_j}` are linearly
independent. -/
theorem exists_linearIndependent_generatorOperator_sub {φ : Fin 1 → ZMod 2} (hφ : φ ≠ 0) :
    ∃ (k : Fin 5 → Fin 7) (b : Fin 5 → Fin 8), LinearIndependent (ZMod 2) fun j =>
      generatorOperator (k j) (parityGraphColumn pairSumBasis φ (b j)) -
        parityGraphColumn pairSumBasis φ (b j) := by
  obtain ⟨p, rfl⟩ := (digitVector_bijective 1).2 φ
  obtain ⟨q, rfl⟩ : ∃ q : Fin 1, q.succ = p := by
    refine ⟨p.pred fun h => hφ ?_, Fin.succ_pred _ _⟩
    subst h
    decide +kernel
  refine ⟨certificateGenerator q, certificateColumn q, ?_⟩
  have h := (Pi.basisFun (ZMod 2) (Fin 5)).linearIndependent.map' (certificateMap q)
    (LinearMap.ker_eq_bot.mpr (certificateMap_injective q))
  simpa only [← columnInclusion_single, generatorOperator_columnInclusion_sub, Function.comp_def,
    Pi.basisFun_apply] using h

end Erdos1162.RegularPairConfiguration
