module

public import Erdos1162.BinarySuffixRank
public import Erdos1162.SmallBinaryProperNormalRank
import Mathlib.Tactic

/-!
# Five-quarter dependent proper price

For transitive 2-groups `U i` of positive degrees `n i`, assume that `U i` does not have excess two
at degree eight whenever the corresponding group `V i` is nonabelian. Assume proper normal subgroups
need at most five normal generators at degree sixteen, and normal subgroups need at most
`n i / 4 + 2` at degrees at least thirty-two. Then at every nonabelian coordinate each proper normal
subgroup of `U i` needs at most `(5/4) * (n i) / 4` normal generators
(`dependentProperPrice_fiveQuarters`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.BinaryPositiveEpimorphism

variable {t : ℕ} (V : Fin t → Type) [∀ i, Group (V i)]

/-- The five-quarter price needs a proper-normal improvement only at
local degree sixteen. Above that degree the general quarter-plus-two
bound fits the available coefficient. -/
theorem dependentProperPrice_fiveQuarters (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hpos : ∀ i, 0 < n i)
    (hU : ∀ i, IsPGroup 2 (U i)) (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i)))
    (hno8 : ∀ i, ¬ AbelianQuotientWord.IsAbelian V i →
      ¬ (HasExcess (U i) (n i) 2 ∧ n i = 8))
    (h16 : ∀ i, n i = 16 → ∀ M : Subgroup (U i), M.Normal → M ≠ ⊤ → normalGenerationNumber M ≤ 5)
    (hlarge : ∀ i, 32 ≤ n i → ∀ M : Subgroup (U i), M.Normal →
      (normalGenerationNumber M : ℝ) ≤ (n i : ℝ)/4+2) :
    DependentProperPrice V n U (5/4) := by
  intro i hna M hM hproper
  let : M.Normal := hM
  let : MulAction.IsPretransitive (U i) (Fin (n i)) := htrans i
  by_cases hs : n i ≤ 8
  · have hsmall := BinaryNormalF.smallBinary_proper_normal_price_quarter hs (U i) (hU i) M hproper
      (fun h8 hexcess => hno8 i hna ⟨hexcess,h8⟩)
    linarith only [hsmall,Nat.cast_nonneg (α := ℝ) (n i)]
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k,hk⟩ := (hU i).card_orbit (⟨0,hpos i⟩ : Fin (n i))
    rw [MulAction.orbit_eq_univ,Nat.card_univ,Nat.card_fin] at hk
    have hk4 : 4 ≤ k := by
      by_contra! hlt
      have hpow := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show k ≤ 3 by omega)
      rw [← hk] at hpow
      exact hs hpow
    by_cases he : k = 4
    · have hdeg : n i = 16 := hk.trans (by norm_num [he])
      norm_num [hdeg]
      exact h16 i hdeg M hM hproper
    · have hd : 32 ≤ n i := by
        rw [hk]
        exact Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 5 ≤ k by omega)
      have hdR : (32:ℝ) ≤ n i := by exact_mod_cast hd
      linarith only [hlarge i hd M hM,hdR]

/-- info: 'Erdos1162.BinaryPositiveEpimorphism.dependentProperPrice_fiveQuarters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dependentProperPrice_fiveQuarters

end Erdos1162.BinaryPositiveEpimorphism
