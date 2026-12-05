module

public import Erdos1162.Statement

/-!
# Degree bookkeeping for permutation subgroups

The identity `2 ⌊n/2⌋ + [n odd] = n` writes the degree in the rank and parity coordinates of the
orbit profiles (`degree_from_rank_parity`). An equality `m = n` gives an equivalence between the
subgroups of `S_m` and of `S_n` that preserves their orders (`subgroupDegreeEquiv`,
`card_subgroupDegreeEquiv`).
-/

@[expose] public section

namespace Erdos1162

/-- Express the degree in the rank and parity coordinates used by the orbit profiles. -/
theorem degree_from_rank_parity (n : ℕ) :
    2 * (n / 2) + (decide (n % 2 = 1)).toNat = n := by
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

/-- Change the displayed degree without changing a permutation subgroup. -/
def subgroupDegreeEquiv {m n : ℕ} (h : m = n) :
    Subgroup (Equiv.Perm (Fin m)) ≃ Subgroup (Equiv.Perm (Fin n)) := by
  cases h
  exact Equiv.refl _

theorem card_subgroupDegreeEquiv {m n : ℕ} (h : m = n) (K : Subgroup (Equiv.Perm (Fin m))) :
    Nat.card (subgroupDegreeEquiv h K) = Nat.card K := by
  cases h
  rfl

end Erdos1162
