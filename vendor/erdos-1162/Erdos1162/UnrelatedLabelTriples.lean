module

public import Erdos1162.BinaryHeadThreeTopPaths
public import Mathlib.Order.Comparable
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-! The thirty-six triples of unrelated labels.

A triple of indices `x < y < z` is unrelated when no two of its members are related by the
one-layer raising order `⊵` in either direction. There are exactly thirty-six unrelated triples.
Listed in lexicographic order of `(x, y, z)` and numbered from `0`, they form the table
`τ : Fin 36 → (Fin 3 → Fin 16)`, checked against its definition by evaluation: every entry is an
increasing unrelated triple, every increasing unrelated triple is an entry, and the entries
increase lexicographically. Consequently every set of at least three pairwise unrelated indices
contains the three labels of some entry. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

open BinaryHeadThreeTopPaths

/-- The thirty-six unrelated triples `τ(c) = (τ_0(c), τ_1(c), τ_2(c))` with
`τ_0(c) < τ_1(c) < τ_2(c)`, listed in lexicographic order and numbered from `0`. -/
def unrelatedTriple : Fin 36 → Fin 3 → Fin 16 :=
  ![![1, 2, 4], ![1, 2, 12], ![1, 4, 10], ![1, 6, 10], ![1, 6, 12], ![1, 10, 12], ![2, 4, 8],
    ![2, 4, 9], ![2, 5, 9], ![2, 9, 12], ![3, 4, 9], ![3, 5, 6], ![3, 5, 9], ![3, 5, 14],
    ![3, 6, 9], ![3, 6, 12], ![3, 6, 13], ![3, 9, 12], ![3, 9, 14], ![3, 13, 14], ![4, 9, 10],
    ![5, 6, 9], ![5, 6, 10], ![5, 6, 11], ![5, 9, 10], ![5, 9, 14], ![5, 11, 14], ![6, 9, 10],
    ![6, 9, 12], ![6, 10, 12], ![6, 10, 13], ![6, 11, 12], ![6, 11, 13], ![7, 11, 13],
    ![9, 10, 12], ![11, 13, 14]]

/-- Every listed triple is increasing and unrelated, checked at each of the thirty-six. -/
private theorem unrelatedTriple_spec :
    ∀ c : Fin 36, unrelatedTriple c 0 < unrelatedTriple c 1 ∧
      unrelatedTriple c 1 < unrelatedTriple c 2 ∧
      IncompRel HeadRaises (unrelatedTriple c 0) (unrelatedTriple c 1) ∧
      IncompRel HeadRaises (unrelatedTriple c 0) (unrelatedTriple c 2) ∧
      IncompRel HeadRaises (unrelatedTriple c 1) (unrelatedTriple c 2) := by
  decide +kernel

/-- Every increasing unrelated triple is listed, checked at every triple of indices. -/
private theorem exists_unrelatedTriple_eq_of_lt :
    ∀ x y z : Fin 16, x < y → y < z → IncompRel HeadRaises x y →
      IncompRel HeadRaises x z → IncompRel HeadRaises y z →
      ∃ c : Fin 36,
        unrelatedTriple c 0 = x ∧ unrelatedTriple c 1 = y ∧ unrelatedTriple c 2 = z := by
  decide +kernel

/-- The table lists exactly the unrelated triples: `(x, y, z)` is `τ(c)` for some `c` iff
`x < y < z` and no two of `x, y, z` are related by the one-layer raising order. -/
theorem exists_unrelatedTriple_eq_iff {x y z : Fin 16} :
    (∃ c : Fin 36, unrelatedTriple c 0 = x ∧ unrelatedTriple c 1 = y ∧ unrelatedTriple c 2 = z) ↔
      x < y ∧ y < z ∧ IncompRel HeadRaises x y ∧ IncompRel HeadRaises x z ∧
        IncompRel HeadRaises y z := by
  constructor
  · rintro ⟨c, rfl, rfl, rfl⟩
    exact unrelatedTriple_spec c
  · rintro ⟨hxy, hyz, h₁, h₂, h₃⟩
    exact exists_unrelatedTriple_eq_of_lt x y z hxy hyz h₁ h₂ h₃

/-- The listed triples increase in lexicographic order of `(τ_0(c), τ_1(c), τ_2(c))`. -/
theorem strictMono_unrelatedTriple :
    StrictMono fun c =>
      toLex (unrelatedTriple c 0, toLex (unrelatedTriple c 1, unrelatedTriple c 2)) := by
  rw [Fin.strictMono_iff_lt_succ]
  decide +kernel

/-- Three pairwise unrelated indices contain a listed triple, checked at every triple of indices. -/
private theorem exists_unrelatedTriple_subset_of_incompRel :
    ∀ x y z : Fin 16, IncompRel HeadRaises x y → IncompRel HeadRaises x z →
      IncompRel HeadRaises y z →
      ∃ c : Fin 36, ∀ k,
        unrelatedTriple c k = x ∨ unrelatedTriple c k = y ∨ unrelatedTriple c k = z := by
  decide +kernel

/-- Three unrelated labels contain a listed triple: if `Y` has at least three elements and no two
distinct elements `x, y ∈ Y` satisfy `x ⊵ y`, then `τ_0(c), τ_1(c), τ_2(c) ∈ Y` for some `c`. -/
theorem exists_unrelatedTriple_mem {Y : Finset (Fin 16)} (hY : 3 ≤ Y.card)
    (hYanti : IsAntichain HeadRaises (Y : Set (Fin 16))) :
    ∃ c : Fin 36, ∀ k, unrelatedTriple c k ∈ Y := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hY
  have hinc {a b : Fin 16} (ha : a ∈ Y) (hb : b ∈ Y) (hab : a ≠ b) :
      IncompRel HeadRaises a b :=
    ⟨hYanti (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab,
      hYanti (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr ha) (Ne.symm hab)⟩
  obtain ⟨c, hc⟩ := exists_unrelatedTriple_subset_of_incompRel x y z (hinc hx hy hxy)
    (hinc hx hz hxz) (hinc hy hz hyz)
  refine ⟨c, fun k => ?_⟩
  rcases hc k with h | h | h <;> rw [h]
  exacts [hx, hy, hz]

end Erdos1162.AlgebraicNormalForm
