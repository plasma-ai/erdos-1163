module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.InformationTheory.Hamming

/-!
# Hamming disparities of colour rows

For a colouring of ordered pairs, `sum_disparity_eq_sum_column` counts Hamming disagreements with a
fixed row by summing over columns. If each colour occurs at most `ρ` times in each column,
`exists_disparity_ge` finds a row at distance at least `|X| - ρ` from the fixed row. The triangle
inequality bounds endpoint disparity along a walk, so if every pair admits a walk of length at most
`d` and each edge has disparity at most `D`, then `|X| - ρ ≤ d D`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162.BabaiDisparity

variable {X C : Type*} [Fintype X] [DecidableEq C]

/-- Counting disagreement pairs by column gives the same total as
summing the Hamming disparities over all second rows. -/
theorem sum_disparity_eq_sum_column (f : X → X → C) (x : X) :
    ∑ y, hammingDist (f x) (f y) = ∑ z, (Finset.univ.filter (fun y => f x z ≠ f y z)).card := by
  calc
    _ = ∑ y : X, ∑ z : X, (if f x z ≠ f y z then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Finset.sum_boole (R := ℕ) (fun z => f x z ≠ f y z) Finset.univ).symm
    _ = ∑ z : X, ∑ y : X, (if f x z ≠ f y z then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_boole (R := ℕ) (fun y => f x z ≠ f y z) Finset.univ

/-- The column bound gives a lower bound on the average for each fixed row. -/
theorem sum_disparity_ge (f : X → X → C) (ρ : ℕ)
    (hρ : ∀ z c, (Finset.univ.filter (fun y => f y z = c)).card ≤ ρ) (x : X) :
    Fintype.card X * (Fintype.card X - ρ) ≤ ∑ y, hammingDist (f x) (f y) := by
  rw [sum_disparity_eq_sum_column]
  calc
    _ = ∑ _ : X, (Fintype.card X - ρ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      have hc := hρ z (f x z)
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
        (fun y => f y z = f x z)
      rw [Finset.card_univ] at hp
      simp only [ne_comm] at hp ⊢
      omega

theorem exists_disparity_ge (f : X → X → C) (ρ : ℕ)
    (hρ : ∀ z c, (Finset.univ.filter (fun y => f y z = c)).card ≤ ρ) (x : X) :
    ∃ y, Fintype.card X - ρ ≤ hammingDist (f x) (f y) := by
  by_contra! h
  have hs : (∑ y, hammingDist (f x) (f y)) < ∑ _ : X, (Fintype.card X - ρ) :=
    Finset.sum_lt_sum_of_nonempty ⟨x,Finset.mem_univ x⟩ (fun y _ => h y)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hs
  exact (not_lt_of_ge (sum_disparity_ge f ρ hρ x)) hs

/-- The triangle bound adds the disparities along a walk. -/
theorem disparity_le_mul_walk_length (f : X → X → C) {G : SimpleGraph X}
    {x y : X} (p : G.Walk x y) (D : ℕ)
    (hD : ∀ a b, G.Adj a b → hammingDist (f a) (f b) ≤ D) :
    hammingDist (f x) (f y) ≤ p.length * D := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    calc
      _ ≤ _ := hammingDist_triangle _ _ _
      _ ≤ D + q.length * D := Nat.add_le_add (hD _ _ hab) ih
      _ = _ := by rw [SimpleGraph.Walk.length_cons,Nat.add_mul,one_mul,Nat.add_comm]

/-- If short walks connect every pair, their uniform edge bound controls
the column degree deficit. -/
theorem deficit_le_of_short_walks (f : X → X → C) {G : SimpleGraph X}
    (ρ D d : ℕ) (hρ : ∀ z c, (Finset.univ.filter (fun y => f y z = c)).card ≤ ρ)
    (hD : ∀ a b, G.Adj a b → hammingDist (f a) (f b) ≤ D)
    (hp : ∀ a b, ∃ p : G.Walk a b, p.length ≤ d) (x : X) :
    Fintype.card X - ρ ≤ d * D := by
  obtain ⟨y,hy⟩ := exists_disparity_ge f ρ hρ x
  obtain ⟨p,hp⟩ := hp x y
  exact hy.trans ((disparity_le_mul_walk_length f p D hD).trans (Nat.mul_le_mul_right _ hp))

end Erdos1162.BabaiDisparity

/-- info: 'Erdos1162.BabaiDisparity.sum_disparity_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BabaiDisparity.sum_disparity_ge

/-- info: 'Erdos1162.BabaiDisparity.deficit_le_of_short_walks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BabaiDisparity.deficit_le_of_short_walks
