module

public import Erdos1162.DigitVectors
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Labels of the eight pairs

The pair `j ∈ Fin 8` with binary digits `j₀, j₁, j₂` has the label
`ℓ(j) = (j₀, j₀ + j₁, j₂ + j₀ j₁) ∈ 𝔽₂³`, and `ℓ` is a bijection from `Fin 8` onto `𝔽₂³`: the
label determines `j₀`, then `j₁`, then `j₂`. Through the labels a function `f` on `𝔽₂³` is read on
the pairs as `f ∘ ℓ`, and a permutation `α` of `𝔽₂³` as `α̂ = ℓ⁻¹ ∘ α ∘ ℓ`. The translations
`τ_w(y) = y + w` give the permutations `τ̂_w` of the pairs; for example `τ̂_{e₃}` exchanges `j`
and `j + 4` for `j < 4`.

The coordinates `y₁, y₂, y₃` of a point `y ∈ 𝔽₂³` are its entries at `0, 1, 2`, and the standard
basis vector `e_{i+1}` is `Pi.single i 1`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- The label `ℓ(j) = (j₀, j₀ + j₁, j₂ + j₀ j₁) ∈ 𝔽₂³` of the pair `j ∈ Fin 8`, where `j₀, j₁, j₂`
are the binary digits of `j`. -/
def pairLabel (j : Fin 8) : Fin 3 → ZMod 2 :=
  ![digitVector 3 j 0, digitVector 3 j 0 + digitVector 3 j 1,
    digitVector 3 j 2 + digitVector 3 j 0 * digitVector 3 j 1]

/-- The labels as a bijection `ℓ : Fin 8 ≃ 𝔽₂³`. The pair with label `y` has the digits
`j₀ = y₁`, `j₁ = y₁ + y₂` and `j₂ = y₃ + j₀ j₁`. -/
def pairLabelEquiv : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun := pairLabel
  invFun y := ⟨((y 0).val + 2 * (y 0 + y 1).val + 4 * (y 2 + y 0 * (y 0 + y 1)).val) % 8,
    Nat.mod_lt _ (by norm_num)⟩
  left_inv := by decide +kernel
  right_inv y := by
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ZMod 2, ![a, b, c] = y :=
      ⟨y 0, y 1, y 2, by ext i; fin_cases i <;> rfl⟩
    revert a b c
    decide +kernel

/-- The function of `pairLabelEquiv` is the label `ℓ`. -/
@[simp] theorem coe_pairLabelEquiv : ⇑pairLabelEquiv = pairLabel :=
  rfl

/-- The coordinate function `y ↦ y_{i+1}` of `𝔽₂³` read on the pairs: its value at `j` is the
entry of the label `ℓ(j)` at `i`. -/
def labelCoordinate (i : Fin 3) : Fin 8 → ZMod 2 :=
  fun j => pairLabel j i

/-- A permutation `α` of `𝔽₂³` read on the pairs, `α̂ = ℓ⁻¹ ∘ α ∘ ℓ`, as an isomorphism of
permutation groups. -/
def pairPerm : Perm (Fin 3 → ZMod 2) ≃* Perm (Fin 8) :=
  pairLabelEquiv.symm.permCongrHom

/-- `α̂(j) = ℓ⁻¹(α(ℓ(j)))`. -/
theorem pairPerm_apply (α : Perm (Fin 3 → ZMod 2)) (j : Fin 8) :
    pairPerm α j = pairLabelEquiv.symm (α (pairLabel j)) :=
  rfl

/-- `ℓ(α̂(j)) = α(ℓ(j))`. -/
theorem pairLabel_pairPerm (α : Perm (Fin 3 → ZMod 2)) (j : Fin 8) :
    pairLabel (pairPerm α j) = α (pairLabel j) :=
  pairLabelEquiv.apply_symm_apply _

/-- The translation `τ_w(y) = y + w` of `𝔽₂³` read on the pairs, `τ̂_w = ℓ⁻¹ ∘ τ_w ∘ ℓ`. -/
def pairTranslation (w : Fin 3 → ZMod 2) : Perm (Fin 8) :=
  pairPerm (Equiv.addRight w)

/-- `ℓ(τ̂_w(j)) = ℓ(j) + w`. -/
theorem pairLabel_pairTranslation (w : Fin 3 → ZMod 2) (j : Fin 8) :
    pairLabel (pairTranslation w j) = pairLabel j + w :=
  pairLabel_pairPerm _ j

/-- `τ̂_0` is the identity. -/
theorem pairTranslation_zero : pairTranslation 0 = 1 := by
  rw [pairTranslation, ← map_one pairPerm]
  congr 1
  ext y : 1
  simp

/-- `τ̂_{w + w'} = τ̂_w τ̂_{w'}`. -/
theorem pairTranslation_add (w w' : Fin 3 → ZMod 2) :
    pairTranslation (w + w') = pairTranslation w * pairTranslation w' := by
  rw [pairTranslation, pairTranslation, pairTranslation, ← map_mul]
  congr 1
  ext y : 1
  simp [add_comm w w', add_assoc]

/-- `τ̂_{-w} = τ̂_w⁻¹`. -/
theorem pairTranslation_neg (w : Fin 3 → ZMod 2) :
    pairTranslation (-w) = (pairTranslation w)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pairTranslation_add, neg_add_cancel, pairTranslation_zero]

/-- `τ̂_{e₃}` exchanges `j` and `j + 4` for `j < 4`: `τ̂_{e₃}(j) = j + 4` in `ℤ/8`. -/
theorem pairTranslation_single_two_apply :
    ∀ j : Fin 8, pairTranslation (Pi.single 2 1) j = j + 4 := by
  decide +kernel

end Erdos1162
