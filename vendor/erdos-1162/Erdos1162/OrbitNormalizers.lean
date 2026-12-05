module

import Erdos1162.NormalizerMap
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Normalizers of the six profile block actions

Defines the block degrees `profileOrbitDegree = (4, 4, 2, 8, 3, 1)` for the dihedral, Klein, cyclic,
extraspecial, symmetric and fixed actions and their relabelling groups `profileOrbitNormalizer`, of
orders `(8, 24, 2, 384, 6, 1)`, where the dihedral and extraspecial ones centralize the flips
`squareFlip` and `octetFlip`. `card_conjugateActions` counts conjugate actions by the normalizer
index, and `profileOrbitNormalizer_index` gives the indices `(3, 1, 1, 105, 1, 1)`.
-/

@[expose] public section

open Equiv Equiv.Perm

namespace Erdos1162

/-- The simultaneous flip of the two pairs in the square action. -/
def squareFlip : Perm (Fin 4) :=
  swap 0 1 * swap 2 3

/-- The simultaneous flip of the four pairs in the degree-eight action. -/
def octetFlip : Perm (Fin 8) :=
  (swap 0 1 * swap 2 3) * (swap 4 5 * swap 6 7)

theorem squareFlip_cycleType : squareFlip.cycleType = {2, 2} :=
  cycleType_swap_mul_swap_of_nodup (by decide)

theorem octetFlip_cycleType : octetFlip.cycleType = {2, 2, 2, 2} := by
  have hd : (swap (0 : Fin 8) 1 * swap 2 3).Disjoint (swap 4 5 * swap 6 7) := by
    intro x
    fin_cases x <;> decide
  rw [octetFlip, hd.cycleType_mul,
    cycleType_swap_mul_swap_of_nodup (x := (0 : Fin 8)) (by decide),
    cycleType_swap_mul_swap_of_nodup (x := (4 : Fin 8)) (by decide)]
  rfl

/-- Block degrees for the dihedral, Klein, cyclic, extraspecial, symmetric and fixed actions. -/
def profileOrbitDegree : Fin 6 → ℕ := ![4, 4, 2, 8, 3, 1]

/-- The permitted relabellings within each type of block. On a dihedral or
extraspecial block these preserve the pairs of the central involution. -/
def profileOrbitNormalizer : (i : Fin 6) → Subgroup (Perm (Fin (profileOrbitDegree i)))
  | 0 => Subgroup.centralizer {squareFlip}
  | 1 => ⊤
  | 2 => ⊤
  | 3 => Subgroup.centralizer {octetFlip}
  | 4 => ⊤
  | 5 => ⊤

theorem card_profileOrbitNormalizer (i : Fin 6) :
    Nat.card (profileOrbitNormalizer i) = ![8, 24, 2, 384, 6, 1] i := by
  fin_cases i
  · change Nat.card (Subgroup.centralizer {squareFlip}) = 8
    rw [nat_card_centralizer, squareFlip_cycleType]
    decide
  · change Nat.card (⊤ : Subgroup (Perm (Fin 4))) = 24
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · change Nat.card (⊤ : Subgroup (Perm (Fin 2))) = 2
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · change Nat.card (Subgroup.centralizer {octetFlip}) = 384
    rw [nat_card_centralizer, octetFlip_cycleType]
    decide
  · change Nat.card (⊤ : Subgroup (Perm (Fin 3))) = 6
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · change Nat.card (⊤ : Subgroup (Perm (Fin 1))) = 1
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

open scoped Pointwise in
/-- The possible conjugate actions on one labelled block are counted by the index
of the group of relabellings. -/
theorem card_conjugateActions {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (Set.range (fun g : G => H.map (MulAut.conj g).toMonoidHom)) =
      (Subgroup.normalizer (H : Set G)).index := by
  let _ := MulAction.compHom (Subgroup G) (MulAut.conj : G →* MulAut G)
  have h : MulAction.stabilizer G H = Subgroup.normalizer (H : Set G) := by
    ext g
    exact (mem_normalizer_iff_map_conj _ _).symm
  change Nat.card (MulAction.orbit G H) = _
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G H), h]
  rfl

/-- There are three labelled square actions and 105 labelled degree-eight actions
on their respective blocks. Each of the other four block types has one action. -/
theorem profileOrbitNormalizer_index (i : Fin 6) :
    (profileOrbitNormalizer i).index = ![3, 1, 1, 105, 1, 1] i := by
  have hs (j : Fin 6) : Nat.card (Perm (Fin (profileOrbitDegree j))) =
      ![24, 24, 2, 40320, 6, 1] j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    fin_cases j <;> decide
  have hm (j : Fin 6) : ![3, 1, 1, 105, 1, 1] j * ![8, 24, 2, 384, 6, 1] j =
      (![24, 24, 2, 40320, 6, 1] j : ℕ) := by
    fin_cases j <;> decide
  have hn (j : Fin 6) : 0 < (![8, 24, 2, 384, 6, 1] j : ℕ) := by
    fin_cases j <;> decide
  apply Nat.eq_of_mul_eq_mul_right (hn i)
  rw [hm, ← card_profileOrbitNormalizer, Subgroup.index_mul_card, hs]

end Erdos1162
