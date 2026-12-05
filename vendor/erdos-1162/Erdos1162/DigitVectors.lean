module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic

/-!
# Digit vectors and linear maps given by codes

The digit vector `ν_n(m) ∈ 𝔽₂ⁿ` of a natural number `m` lists the binary digits of `m` at the
places `0, …, n - 1`. Every vector of `𝔽₂ⁿ` is the digit vector of exactly one number below
`2 ^ n`, its code. A family `c = (c_0, …, c_{k-1})` of codes gives the linear map
`Col_n(c) : 𝔽₂ᵏ → 𝔽₂ⁿ` whose matrix has column `j` equal to `ν_n(c_j)`, so that vectors and
linear maps over `𝔽₂` can be written with numerals. The entries of `ν_n(m)` are computed by
`Nat.testBit` and the map is Mathlib's linear map of a matrix, so both reduce by evaluation.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- The digit vector `ν_n(m) ∈ 𝔽₂ⁿ`: its entry at `i < n` is the binary digit of `m` at place
`i`. Digits at places `n` and above are ignored. -/
def digitVector (n m : ℕ) : Fin n → ZMod 2 :=
  fun i => if m.testBit i then 1 else 0

/-- The entry of `ν_n(m)` at `i` is the binary digit of `m` at place `i`. -/
theorem digitVector_apply (n m : ℕ) (i : Fin n) :
    digitVector n m i = if m.testBit i then 1 else 0 :=
  rfl

/-- Two numbers below `2 ^ n` with the same digit vector in `𝔽₂ⁿ` are equal. -/
theorem digitVector_injective (n : ℕ) :
    Function.Injective fun m : Fin (2 ^ n) => digitVector n m := by
  intro a b h
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < n
  · have h' := congrFun h ⟨i, hi⟩
    simp only [digitVector_apply] at h'
    cases ha : (a : ℕ).testBit i <;> cases hb : (b : ℕ).testBit i <;>
      simp_all
  · have hn : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hn),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hn)]

/-- Every vector of `𝔽₂ⁿ` is the digit vector `ν_n(m)` of exactly one `m < 2 ^ n`, its code. -/
theorem digitVector_bijective (n : ℕ) :
    Function.Bijective fun m : Fin (2 ^ n) => digitVector n m := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨digitVector_injective n, by simp⟩

/-- The linear map `Col_n(c) : 𝔽₂ᵏ → 𝔽₂ⁿ` given by the codes `c = (c_0, …, c_{k-1})`: the linear
map of the matrix whose column `j` is the digit vector `ν_n(c_j)`. -/
def linearMapOfCodes (n : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] Fin n → ZMod 2 :=
  (Matrix.of fun i j => digitVector n (c j) i).mulVecLin

/-- `Col_n(c)(x) = ∑_j x_j ν_n(c_j)`. -/
theorem linearMapOfCodes_apply (n : ℕ) {k : ℕ} (c : Fin k → ℕ) (x : Fin k → ZMod 2) :
    linearMapOfCodes n c x = ∑ j, x j • digitVector n (c j) := by
  funext i
  simp [linearMapOfCodes, Matrix.mulVec, dotProduct, mul_comm]

/-- The columns of a map given by codes: `Col_n(c)(1_j) = ν_n(c_j)`. -/
theorem linearMapOfCodes_single (n : ℕ) {k : ℕ} (c : Fin k → ℕ) (j : Fin k) :
    linearMapOfCodes n c (Pi.single j 1) = digitVector n (c j) := by
  rw [linearMapOfCodes, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

/-- The range of `Col_n(c)` is the span of its columns `ν_n(c_j)`. -/
theorem range_linearMapOfCodes (n : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    LinearMap.range (linearMapOfCodes n c) =
      Submodule.span (ZMod 2) (Set.range fun j => digitVector n (c j)) := by
  rw [linearMapOfCodes, Matrix.range_mulVecLin]
  rfl

/-- `Col_n(c)` is injective exactly when its columns `ν_n(c_j)` are linearly independent. -/
theorem linearMapOfCodes_injective_iff (n : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    Function.Injective (linearMapOfCodes n c) ↔
      LinearIndependent (ZMod 2) fun j => digitVector n (c j) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  have h : ⇑(linearMapOfCodes n c) =
      ⇑(Fintype.linearCombination (ZMod 2) fun j => digitVector n (c j)) := by
    funext x
    rw [linearMapOfCodes_apply, Fintype.linearCombination_apply]
  rw [h]

/-- `Col_n(c)` is injective when a linear map `L` sends each column `ν_n(c_j)` to `1_j`. -/
theorem linearMapOfCodes_injective_of_apply_digitVector (n : ℕ) {k : ℕ} (c : Fin k → ℕ)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] Fin k → ZMod 2)
    (hL : ∀ j, L (digitVector n (c j)) = Pi.single j 1) :
    Function.Injective (linearMapOfCodes n c) := by
  have hcomp : L.comp (linearMapOfCodes n c) = LinearMap.id :=
    (Pi.basisFun (ZMod 2) (Fin k)).ext fun j => by
      rw [Pi.basisFun_apply, LinearMap.comp_apply, linearMapOfCodes_single, hL, LinearMap.id_apply]
  intro x y h
  have hx := LinearMap.congr_fun hcomp x
  have hy := LinearMap.congr_fun hcomp y
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, h]

end Erdos1162
