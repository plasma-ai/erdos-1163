module

public import Erdos1162.BinaryEightPairCoordinates
public import Erdos1162.PairLabels
public import Erdos1162.ParityGraphs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The extraspecial configuration on the eight pairs

The extraspecial configuration consists of the group `Q` of the maps `α̂` read on the pairs from
the affine maps `α(y) = y + (β y₂ + γ y₃) e₁ + w` of `𝔽₂³`, with `β, γ ∈ 𝔽₂` and `w ∈ 𝔽₂³`, a
transitive extraspecial group of order `32`; the displacement space `W` of the functions
`y ↦ c₀ + c₂ y₂ + c₃ y₃` read on the pairs, invariant under `Q`; and the pair-sum basis
`s₀ = 𝟙, s₁ = ŷ₂, s₂ = ŷ₃` of `W`.

The generator list pairs the identity with the basis `𝟙, ŷ₂, ŷ₃` of `W`, and the zero
displacement with the generating set `τ̂_{e₂}, τ̂_{e₃}, α̂_{1,0,0}, α̂_{0,1,0}` of `Q`; the
operator of generator `k` is the pair operator `A_k = A(σ_k, a_k)` (`binaryPairAffineRow`) on
the pair-coordinate space `P = 𝔽₂¹⁶`. The forms are `φ = ν₃(p)` for `p < 8`, with column codes
and column inclusions `C_p : 𝔽₂¹⁰ → P` onto the parity graphs `Γ_φ`.

The displacement certificates: for each form `φ ≠ 0`, seven generator indices `k_j` and column
indices `b_j` such that the vectors `A_{k_j} c_{b_j} - c_{b_j}` are linearly independent, given
as the values `D(1_j)` of an injective linear map `D : 𝔽₂⁷ → P`. Injectivity is certified by
left inverses checked by evaluation.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.ExtraspecialPairConfiguration

/-! ### The affine maps and the group -/

/-- The affine map `α_{β,γ,w}(y) = y + (β y₂ + γ y₃) e₁ + w` of `𝔽₂³`. -/
def affineMap (β γ : ZMod 2) (w : Fin 3 → ZMod 2) : Perm (Fin 3 → ZMod 2) where
  toFun y := y + (β * y 1 + γ * y 2) • Pi.single 0 1 + w
  invFun y := y - w - (β * (y 1 - w 1) + γ * (y 2 - w 2)) • Pi.single 0 1
  left_inv y := by
    funext i
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] <;>
      ring
  right_inv y := by
    funext i
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] <;>
      ring

/-- `α_{β,γ,w}(y) = y + (β y₂ + γ y₃) e₁ + w`. -/
theorem affineMap_apply (β γ : ZMod 2) (w y : Fin 3 → ZMod 2) :
    affineMap β γ w y = y + (β * y 1 + γ * y 2) • Pi.single 0 1 + w :=
  rfl

/-- `α_{0,0,w}` is the translation `τ_w`. -/
theorem affineMap_zero_zero (w : Fin 3 → ZMod 2) : affineMap 0 0 w = Equiv.addRight w := by
  ext y : 1
  simp [affineMap_apply]

/-- The composite of two affine maps: `α_{β,γ,w} α_{β',γ',w'} = α_{β+β', γ+γ', w''}` with
`w'' = w + w' + (β w'₂ + γ w'₃) e₁`. -/
theorem affineMap_mul (β γ β' γ' : ZMod 2) (w w' : Fin 3 → ZMod 2) :
    affineMap β γ w * affineMap β' γ' w' =
      affineMap (β + β') (γ + γ') (w + w' + (β * w' 1 + γ * w' 2) • Pi.single 0 1) := by
  ext y i : 2
  fin_cases i <;>
    simp only [Perm.mul_apply, affineMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] <;>
    ring

/-- The inverse of an affine map: `α_{β,γ,w}⁻¹ = α_{-β, -γ, -w + (β w₂ + γ w₃) e₁}`. -/
theorem affineMap_inv (β γ : ZMod 2) (w : Fin 3 → ZMod 2) :
    (affineMap β γ w)⁻¹ = affineMap (-β) (-γ) (-w + (β * w 1 + γ * w 2) • Pi.single 0 1) := by
  rw [Equiv.Perm.inv_def]
  ext y i : 2
  fin_cases i <;>
    simp only [affineMap, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] <;>
    ring

/-- The group `Q` of the extraspecial configuration: the affine maps `α_{β,γ,w}` read on the
pairs, a transitive extraspecial group of order `32`. -/
def pairGroup : Subgroup (Perm (Fin 8)) where
  carrier := {σ | ∃ β γ : ZMod 2, ∃ w, pairPerm (affineMap β γ w) = σ}
  mul_mem' := by
    rintro _ _ ⟨β, γ, w, rfl⟩ ⟨β', γ', w', rfl⟩
    exact ⟨_, _, _, by rw [← affineMap_mul, map_mul]⟩
  one_mem' := ⟨0, 0, 0, by rw [affineMap_zero_zero]; exact pairTranslation_zero⟩
  inv_mem' := by
    rintro _ ⟨β, γ, w, rfl⟩
    exact ⟨_, _, _, by rw [← affineMap_inv, map_inv]⟩

/-- `σ ∈ Q` exactly when `σ = α̂_{β,γ,w}` for some `β, γ ∈ 𝔽₂` and `w ∈ 𝔽₂³`. -/
theorem mem_pairGroup {σ : Perm (Fin 8)} :
    σ ∈ pairGroup ↔ ∃ β γ : ZMod 2, ∃ w, pairPerm (affineMap β γ w) = σ :=
  Iff.rfl

/-- The translations `τ̂_w` lie in `Q`. -/
theorem pairTranslation_mem_pairGroup (w : Fin 3 → ZMod 2) : pairTranslation w ∈ pairGroup :=
  ⟨0, 0, w, by rw [affineMap_zero_zero, pairTranslation]⟩

/-! ### The displacement space and the pair-sum basis -/

/-- The displacement space `W` of the extraspecial configuration: the functions
`f(y) = c₀ + c₂ y₂ + c₃ y₃` read on the pairs, of dimension `3`. -/
def displacementSpace : Submodule (ZMod 2) (Fin 8 → ZMod 2) where
  carrier := {a | ∃ c₀ c₂ c₃ : ZMod 2, ∀ j, a j = c₀ + c₂ * pairLabel j 1 + c₃ * pairLabel j 2}
  add_mem' := by
    rintro a a' ⟨c₀, c₂, c₃, ha⟩ ⟨c₀', c₂', c₃', ha'⟩
    refine ⟨c₀ + c₀', c₂ + c₂', c₃ + c₃', fun j => ?_⟩
    rw [Pi.add_apply, ha, ha']
    ring
  zero_mem' := ⟨0, 0, 0, fun j => by simp⟩
  smul_mem' := by
    rintro c a ⟨c₀, c₂, c₃, ha⟩
    refine ⟨c * c₀, c * c₂, c * c₃, fun j => ?_⟩
    rw [Pi.smul_apply, ha, smul_eq_mul]
    ring

/-- `a ∈ W` exactly when `a(j) = c₀ + c₂ ℓ(j)₂ + c₃ ℓ(j)₃` for some coefficients. -/
theorem mem_displacementSpace {a : Fin 8 → ZMod 2} :
    a ∈ displacementSpace ↔
      ∃ c₀ c₂ c₃ : ZMod 2, ∀ j, a j = c₀ + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 :=
  Iff.rfl

/-- `W` is invariant under `Q` permuting coordinates: `a ∘ σ ∈ W` for `σ ∈ Q` and `a ∈ W`. -/
theorem comp_mem_displacementSpace {σ : Perm (Fin 8)} (hσ : σ ∈ pairGroup)
    {a : Fin 8 → ZMod 2} (ha : a ∈ displacementSpace) : a ∘ σ ∈ displacementSpace := by
  obtain ⟨β, γ, w, rfl⟩ := hσ
  obtain ⟨c₀, c₂, c₃, ha⟩ := ha
  refine ⟨c₀ + c₂ * w 1 + c₃ * w 2, c₂, c₃, fun j => ?_⟩
  rw [Function.comp_apply, ha, pairLabel_pairPerm, affineMap_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), mul_zero, add_zero]
  ring

/-- The pair-sum basis `s₀ = 𝟙, s₁ = ŷ₂, s₂ = ŷ₃` of the extraspecial configuration, an ordered
basis of `W`. -/
def pairSumBasis : Fin 3 → Fin 8 → ZMod 2 :=
  ![fun _ => 1, labelCoordinate 1, labelCoordinate 2]

/-- The pair-sum basis is linearly independent. -/
theorem linearIndependent_pairSumBasis : LinearIndependent (ZMod 2) pairSumBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ZMod 2, ![a, b, c] = g :=
    ⟨g 0, g 1, g 2, by ext i; fin_cases i <;> rfl⟩
  revert a b c
  decide +kernel

/-- The pair-sum layer `S` spanned by the pair-sum basis is `W`. -/
theorem span_range_pairSumBasis :
    Submodule.span (ZMod 2) (Set.range pairSumBasis) = displacementSpace := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    have h : ∀ i : Fin 3, ∃ c₀ c₂ c₃ : ZMod 2,
        ∀ j, pairSumBasis i j = c₀ + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 := by
      decide +kernel
    exact h i
  · rintro a ⟨c₀, c₂, c₃, ha⟩
    have h : a = c₀ • pairSumBasis 0 + c₂ • pairSumBasis 1 + c₃ • pairSumBasis 2 := by
      funext j
      rw [ha]
      simp [pairSumBasis, labelCoordinate]
    rw [h]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-! ### The generator list -/

/-- The permutations `σ_k` of the generator list: the identity for `k < 3`, then `τ̂_{e₂}`,
`τ̂_{e₃}`, `α̂_{1,0,0}` and `α̂_{0,1,0}`. -/
def generatorPerm : Fin 7 → Perm (Fin 8) :=
  ![1, 1, 1, pairTranslation (Pi.single 1 1), pairTranslation (Pi.single 2 1),
    pairPerm (affineMap 1 0 0), pairPerm (affineMap 0 1 0)]

/-- The displacements `a_k` of the generator list: the basis `𝟙, ŷ₂, ŷ₃` of `W` for `k < 3`,
then `0`. -/
def generatorDisplacement : Fin 7 → Fin 8 → ZMod 2 :=
  ![fun _ => 1, labelCoordinate 1, labelCoordinate 2, 0, 0, 0, 0]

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
  · exact pairTranslation_mem_pairGroup _
  · exact pairTranslation_mem_pairGroup _
  · exact ⟨1, 0, 0, rfl⟩
  · exact ⟨0, 1, 0, rfl⟩

/-- Every `a_k` lies in `W`. -/
theorem generatorDisplacement_mem_displacementSpace (k : Fin 7) :
    generatorDisplacement k ∈ displacementSpace := by
  have h : ∀ k : Fin 7, ∃ c₀ c₂ c₃ : ZMod 2,
      ∀ j, generatorDisplacement k j = c₀ + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 := by
    decide +kernel
  exact h k

/-! ### Column codes and column inclusions -/

/-- The column codes of the extraspecial configuration: `columnCode p b` is the code of the
standard column `b` of the parity graph of the form `ν₃(p)`. -/
def columnCode : Fin 8 → Fin 10 → ℕ :=
  ![![65280, 26112, 30720, 129, 65, 33, 17, 9, 5, 3],
    ![65281, 26112, 30720, 129, 65, 33, 17, 9, 5, 3],
    ![65280, 26113, 30720, 129, 65, 33, 17, 9, 5, 3],
    ![65281, 26113, 30720, 129, 65, 33, 17, 9, 5, 3],
    ![65280, 26112, 30721, 129, 65, 33, 17, 9, 5, 3],
    ![65281, 26112, 30721, 129, 65, 33, 17, 9, 5, 3],
    ![65280, 26113, 30721, 129, 65, 33, 17, 9, 5, 3],
    ![65281, 26113, 30721, 129, 65, 33, 17, 9, 5, 3]]

/-- The digit vector of `columnCode p b` is the standard column `b` of `Γ_{ν₃(p)}`. -/
theorem digitVector_columnCode : ∀ (p : Fin 8) (b : Fin 10),
    digitVector 16 (columnCode p b) = parityGraphColumn pairSumBasis (digitVector 3 p) b := by
  decide +kernel

/-- The column inclusion `C_p : 𝔽₂¹⁰ → P`, the linear map given by the column codes of `p`. -/
def columnInclusion (p : Fin 8) : (Fin 10 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  linearMapOfCodes 16 (columnCode p)

/-- `C_p(1_b)` is the standard column `b` of `Γ_{ν₃(p)}`. -/
theorem columnInclusion_single (p : Fin 8) (b : Fin 10) :
    columnInclusion p (Pi.single b 1) = parityGraphColumn pairSumBasis (digitVector 3 p) b := by
  rw [columnInclusion, linearMapOfCodes_single, digitVector_columnCode]

/-- The range of `C_p` is the parity graph `Γ_{ν₃(p)}`. -/
theorem range_columnInclusion (p : Fin 8) :
    LinearMap.range (columnInclusion p) = parityGraph pairSumBasis (digitVector 3 p) := by
  rw [columnInclusion, range_linearMapOfCodes, ← span_range_parityGraphColumn]
  exact congrArg _ (congrArg Set.range (funext (digitVector_columnCode p)))

/-- `C_p` is injective. -/
theorem columnInclusion_injective (p : Fin 8) : Function.Injective (columnInclusion p) := by
  rw [columnInclusion, linearMapOfCodes_injective_iff, funext (digitVector_columnCode p)]
  exact linearIndependent_parityGraphColumn linearIndependent_pairSumBasis _

/-! ### The displacement certificates -/

/-- The generator indices `k_j` of the certificate for the form number `q + 1`. -/
def certificateGenerator : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 4],
    ![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 3]]

/-- The column indices `b_j` of the certificate for the form number `q + 1`. -/
def certificateColumn : Fin 7 → Fin 7 → Fin 10 :=
  ![![0, 1, 2, 2, 0, 1, 4],
    ![0, 1, 2, 2, 1, 4, 1],
    ![0, 1, 2, 2, 0, 1, 4],
    ![0, 1, 2, 2, 1, 2, 4],
    ![0, 1, 2, 2, 0, 1, 4],
    ![0, 1, 2, 2, 1, 2, 4],
    ![0, 1, 2, 2, 0, 1, 4]]

/-- The codes of the vectors `A_{k_j} c_{b_j} - c_{b_j}` of the certificate for the form number
`q + 1`. -/
def certificateCode : Fin 7 → Fin 7 → ℕ :=
  ![![255, 102, 120, 96, 5, 65280, 85],
    ![255, 102, 120, 96, 65285, 85, 17],
    ![255, 102, 120, 96, 5, 65285, 85],
    ![255, 102, 120, 96, 65280, 5, 85],
    ![255, 102, 120, 96, 5, 65280, 85],
    ![255, 102, 120, 96, 65285, 5, 85],
    ![255, 102, 120, 96, 5, 65285, 85]]

/-- The map `D_q : 𝔽₂⁷ → P` of the certificate for the form number `q + 1`, given by its codes. -/
def certificateMap (q : Fin 7) : (Fin 7 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  linearMapOfCodes 16 (certificateCode q)

/-- The codes of left inverses `L_q : P → 𝔽₂⁷` of the maps `D_q`. -/
private def certificateLeftInverseCode : Fin 7 → Fin 16 → ℕ :=
  ![![15, 21, 31, 92, 80, 8, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0],
    ![15, 21, 31, 67, 79, 119, 127, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![15, 21, 31, 92, 80, 8, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0],
    ![15, 37, 47, 108, 96, 8, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0],
    ![15, 21, 31, 92, 80, 8, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0],
    ![15, 37, 47, 108, 96, 8, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0],
    ![15, 21, 31, 92, 80, 8, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0]]

/-- `L_q(D_q(1_j)) = 1_j`. -/
private theorem certificateLeftInverse_apply : ∀ (q : Fin 7) (j : Fin 7),
    linearMapOfCodes 7 (certificateLeftInverseCode q) (digitVector 16 (certificateCode q j)) =
      Pi.single j 1 := by
  decide +kernel

/-- `D_q` is injective. -/
theorem certificateMap_injective (q : Fin 7) : Function.Injective (certificateMap q) :=
  linearMapOfCodes_injective_of_apply_digitVector 16 _ _ (certificateLeftInverse_apply q)

/-- The certificate identity `A_{k_j}(C_p(1_{b_j})) - C_p(1_{b_j}) = D_q(1_j)` for `p = q + 1`. -/
theorem generatorOperator_columnInclusion_sub : ∀ (q : Fin 7) (j : Fin 7),
    generatorOperator (certificateGenerator q j)
        (columnInclusion q.succ (Pi.single (certificateColumn q j) 1)) -
      columnInclusion q.succ (Pi.single (certificateColumn q j) 1) =
      certificateMap q (Pi.single j 1) := by
  decide +kernel

/-- The displacement certificates in data form: for each form number `p = q + 1` there are an
injective linear map `D : 𝔽₂⁷ → P`, generator indices `k_j` and column indices `b_j` with
`A_{k_j}(C_p(1_{b_j})) - C_p(1_{b_j}) = D(1_j)` for every `j`. -/
theorem exists_displacementCertificate (q : Fin 7) :
    ∃ D : (Fin 7 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2, Function.Injective D ∧
      ∃ (k : Fin 7 → Fin 7) (b : Fin 7 → Fin 10), ∀ j,
        generatorOperator (k j) (columnInclusion q.succ (Pi.single (b j) 1)) -
          columnInclusion q.succ (Pi.single (b j) 1) = D (Pi.single j 1) :=
  ⟨certificateMap q, certificateMap_injective q, certificateGenerator q, certificateColumn q,
    generatorOperator_columnInclusion_sub q⟩

/-- The displacement certificates of the extraspecial configuration: for every form `φ ≠ 0`
with standard columns `c_b` of `Γ_φ`, there are generator indices `k_j` and column indices `b_j`,
for `j < 7`, such that the seven vectors `A_{k_j} c_{b_j} - c_{b_j}` are linearly independent. -/
theorem exists_linearIndependent_generatorOperator_sub {φ : Fin 3 → ZMod 2} (hφ : φ ≠ 0) :
    ∃ (k : Fin 7 → Fin 7) (b : Fin 7 → Fin 10), LinearIndependent (ZMod 2) fun j =>
      generatorOperator (k j) (parityGraphColumn pairSumBasis φ (b j)) -
        parityGraphColumn pairSumBasis φ (b j) := by
  obtain ⟨p, rfl⟩ := (digitVector_bijective 3).2 φ
  obtain ⟨q, rfl⟩ : ∃ q : Fin 7, q.succ = p := by
    refine ⟨p.pred fun h => hφ ?_, Fin.succ_pred _ _⟩
    subst h
    decide +kernel
  refine ⟨certificateGenerator q, certificateColumn q, ?_⟩
  have h := (Pi.basisFun (ZMod 2) (Fin 7)).linearIndependent.map' (certificateMap q)
    (LinearMap.ker_eq_bot.mpr (certificateMap_injective q))
  simpa only [← columnInclusion_single, generatorOperator_columnInclusion_sub, Function.comp_def,
    Pi.basisFun_apply] using h

end Erdos1162.ExtraspecialPairConfiguration
