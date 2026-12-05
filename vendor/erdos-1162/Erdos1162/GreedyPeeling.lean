module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Max

/-! Greedy peeling of finite sets by a score.

A score assigns a real number `ρ a T` to every label `a` and finite set `T` of labels. A greedy
peeling of a finite set `T` is a list that starts with an element of `T` of largest score in
`T` and continues with a greedy peeling of the rest; the empty list peels the empty set. Every
finite set has a greedy peeling. A greedy peeling of `T` lists the elements of `T` without
repetition, and each of its entries has the largest score among the entries from its position
on, measured in the set of those entries. A greedy peeling of all of `Fin t`, read backwards,
lists a permutation of `Fin t`. -/

@[expose] public section

namespace Erdos1162

variable {Ω : Type*} [DecidableEq Ω]

/-- `IsGreedyPeeling ρ T l`: the list `l` is a greedy peeling of the finite set `T` for the
score `ρ`. The empty list is a greedy peeling of the empty set, and `a :: l` is a greedy peeling
of `T` when `a ∈ T` has the largest score `ρ a T` among the elements of `T` and `l` is a greedy
peeling of `T \ {a}`. -/
inductive IsGreedyPeeling (ρ : Ω → Finset Ω → ℝ) : Finset Ω → List Ω → Prop
  /-- The empty list is a greedy peeling of the empty set. -/
  | nil : IsGreedyPeeling ρ ∅ []
  /-- An element `a` of largest score in `T`, followed by a greedy peeling of `T \ {a}`, is a
  greedy peeling of `T`. -/
  | cons {T : Finset Ω} {a : Ω} {l : List Ω} (ha : a ∈ T) (hmax : ∀ b ∈ T, ρ b T ≤ ρ a T)
      (hl : IsGreedyPeeling ρ (T.erase a) l) : IsGreedyPeeling ρ T (a :: l)

namespace IsGreedyPeeling

variable {ρ : Ω → Finset Ω → ℝ} {T : Finset Ω} {l : List Ω}

/-- The list `a :: l` is a greedy peeling of `T` exactly when `a ∈ T` has the largest score in
`T` and `l` is a greedy peeling of `T \ {a}`. -/
theorem cons_iff {a : Ω} :
    IsGreedyPeeling ρ T (a :: l) ↔
      a ∈ T ∧ (∀ b ∈ T, ρ b T ≤ ρ a T) ∧ IsGreedyPeeling ρ (T.erase a) l := by
  constructor
  · rintro (_ | ⟨ha, hmax, hl⟩)
    exact ⟨ha, hmax, hl⟩
  · rintro ⟨ha, hmax, hl⟩
    exact cons ha hmax hl

/-- The set of entries of a greedy peeling of `T` is `T`. -/
theorem toFinset_eq (h : IsGreedyPeeling ρ T l) : l.toFinset = T := by
  induction h with
  | nil => rfl
  | cons ha _ _ ih => rw [List.toFinset_cons, ih, Finset.insert_erase ha]

/-- The entries of a greedy peeling are pairwise distinct. -/
theorem nodup (h : IsGreedyPeeling ρ T l) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons T a l _ _ hl ih =>
    refine List.nodup_cons.mpr ⟨fun hal => Finset.notMem_erase a T ?_, ih⟩
    rw [← hl.toFinset_eq]
    exact List.mem_toFinset.mpr hal

/-- A greedy peeling of `T` has `|T|` entries. -/
theorem length_eq (h : IsGreedyPeeling ρ T l) : l.length = T.card := by
  rw [← h.toFinset_eq, List.toFinset_card_of_nodup h.nodup]

/-- The entries of a greedy peeling from position `k` on form a greedy peeling of their set. -/
theorem drop (h : IsGreedyPeeling ρ T l) (k : ℕ) :
    IsGreedyPeeling ρ (l.drop k).toFinset (l.drop k) := by
  induction h generalizing k with
  | nil => simpa using nil
  | cons ha hmax hl ih =>
    cases k with
    | zero =>
      rw [List.drop_zero, (cons ha hmax hl).toFinset_eq]
      exact cons ha hmax hl
    | succ k => exact ih k

/-- Each entry `l[k]` of a greedy peeling has the largest score among the entries from position
`k` on, measured in their set `T_k`: `ρ b T_k ≤ ρ l[k] T_k` for every `b ∈ T_k`. -/
theorem score_le (h : IsGreedyPeeling ρ T l) {k : ℕ} (hk : k < l.length) {b : Ω}
    (hb : b ∈ (l.drop k).toFinset) :
    ρ b (l.drop k).toFinset ≤ ρ l[k] (l.drop k).toFinset := by
  have hd := h.drop k
  rw [List.drop_eq_getElem_cons hk] at hd hb ⊢
  exact (cons_iff.mp hd).2.1 b hb

/-- A greedy peeling of all of `Fin t`, read backwards, lists a permutation `σ` of `Fin t`:
`[σ 0, …, σ (t - 1)]` is the reverse of the peeling. -/
theorem exists_perm_ofFn_eq_reverse {t : ℕ} {ρ : Fin t → Finset (Fin t) → ℝ}
    {l : List (Fin t)} (h : IsGreedyPeeling ρ Finset.univ l) :
    ∃ σ : Equiv.Perm (Fin t), List.ofFn σ = l.reverse := by
  have hlen : l.reverse.length = t := by
    rw [List.length_reverse, h.length_eq, Finset.card_univ, Fintype.card_fin]
  let f : Fin t → Fin t := fun k => l.reverse[(k : ℕ)]'(hlen.symm ▸ k.2)
  have hf : Function.Injective f := fun i j hij =>
    Fin.ext ((List.nodup_reverse.mpr h.nodup).getElem_inj_iff.mp hij)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  rfl

end IsGreedyPeeling

/-- Every finite set has a greedy peeling, for every score. -/
theorem exists_isGreedyPeeling (ρ : Ω → Finset Ω → ℝ) (T : Finset Ω) :
    ∃ l, IsGreedyPeeling ρ T l := by
  by_contra hT
  -- Take a set without a greedy peeling that is minimal for strict inclusion.
  obtain ⟨M, hM, hmin⟩ :=
    wellFounded_lt.has_min {S : Finset Ω | ¬∃ l, IsGreedyPeeling ρ S l} ⟨T, hT⟩
  have hM' : ¬∃ l, IsGreedyPeeling ρ M l := hM
  -- It is not empty, since the empty list peels the empty set.
  have hne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hM' ⟨[], by rw [h]; exact .nil⟩
  obtain ⟨a, ha, hmax⟩ := M.exists_max_image (fun b => ρ b M) hne
  -- The smaller set `M \ {a}` has a greedy peeling, and `a` in front gives one of `M`.
  obtain ⟨l, hl⟩ : ∃ l, IsGreedyPeeling ρ (M.erase a) l := by
    by_contra hl
    exact hmin _ hl (Finset.erase_ssubset ha)
  exact hM' ⟨a :: l, .cons ha hmax hl⟩

end Erdos1162
