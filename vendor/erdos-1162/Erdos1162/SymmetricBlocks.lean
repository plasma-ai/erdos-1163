module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Symmetric blocks and their sign quotients

`symmetricBlock n` is the full symmetric group on `n` points, transitive and with full normalizer.
`symmetricBlockSign n` sends a permutation to its sign in a one-dimensional binary space,
surjectively for `n ≥ 2`, with kernel of order `1` for `n = 2` and `3` for `n = 3`, and
`fixedBlockQuotient` gives the fixed-point block no binary dimensions. These supply the symmetric
profile blocks of degrees one, two and three.
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- The full symmetric action on a block. Degrees one, two and three occur in the model. -/
abbrev symmetricBlock (n : ℕ) : Subgroup (Perm (Fin n)) := ⊤

theorem symmetricBlock_transitive (n : ℕ) (x y : Fin n) :
    ∃ g : symmetricBlock n, g.val x = y :=
  ⟨⟨swap x y, trivial⟩, swap_apply_left _ _⟩

theorem symmetricBlock_normalizer (n : ℕ) :
    Subgroup.normalizer (symmetricBlock n : Set (Perm (Fin n))) = ⊤ :=
  Subgroup.normalizer_eq_top _

/-- Encode the two values of a permutation sign in a one-dimensional binary space. -/
def signBit : ℤˣ →* Multiplicative (Fin 1 → ZMod 2) where
  toFun u := Multiplicative.ofAdd (fun _ => if u = 1 then 0 else 1)
  map_one' := by rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private theorem signBit_surjective : Function.Surjective signBit := by
  intro v
  have hv : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hv (v.toAdd 0) with h | h
  · refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i
    exact h.symm
  · refine ⟨-1, ?_⟩
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i
    exact h.symm

/-- The binary sign quotient on a symmetric block. -/
def symmetricBlockSign (n : ℕ) : symmetricBlock n →* Multiplicative (Fin 1 → ZMod 2) :=
  signBit.comp (Equiv.Perm.sign.comp (symmetricBlock n).subtype)

theorem symmetricBlockSign_surjective (n : ℕ) [Nontrivial (Fin n)] :
    Function.Surjective (symmetricBlockSign n) := by
  have h : Function.Surjective (symmetricBlock n).subtype := fun g => ⟨⟨g, trivial⟩, rfl⟩
  exact signBit_surjective.comp ((Equiv.Perm.sign_surjective (Fin n)).comp h)

private theorem symmetricBlockSign_card (n : ℕ) [Nontrivial (Fin n)] :
    2 * Nat.card (symmetricBlockSign n).ker = n.factorial := by
  have h := (symmetricBlockSign n).ker.index_mul_card
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (symmetricBlockSign_surjective n),
    Subgroup.card_top] at h
  change Nat.card (Fin 1 → ZMod 2) * _ = Nat.card (⊤ : Subgroup (Perm (Fin n))) at h
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin, Nat.card_fun, Nat.card_fin] at h
  simpa using h

theorem cyclicBlockSign_card_ker : Nat.card (symmetricBlockSign 2).ker = 1 := by
  have h := symmetricBlockSign_card 2
  change 2 * _ = 2 at h
  omega

theorem threeBlockSign_card_ker : Nat.card (symmetricBlockSign 3).ker = 3 := by
  have h := symmetricBlockSign_card 3
  change 2 * _ = 6 at h
  omega

/-- The fixed-point block contributes zero binary dimensions. -/
def fixedBlockQuotient : symmetricBlock 1 →* Multiplicative (Fin 0 → ZMod 2) := 1

theorem fixedBlockQuotient_surjective : Function.Surjective fixedBlockQuotient :=
  fun _ => ⟨1, Subsingleton.elim _ _⟩

theorem fixedBlockQuotient_card_ker : Nat.card fixedBlockQuotient.ker = 1 := by
  exact Nat.card_unique

end Erdos1162
