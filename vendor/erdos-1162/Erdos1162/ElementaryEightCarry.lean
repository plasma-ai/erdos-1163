module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Moment carries on eight regular labels

For binary functions on `BitVec 3`, write `Δ_a v = v(a ⊕ ·) + v` and let `J`, `J²`, `J³` denote
vanishing of moments of degree below one, two and three. For distinct nonzero `a,b`,
`Δ_b v + Δ_a w ∈ J²` implies `Δ_a v ∈ J²` (`square_inJ2_of_mixed_inJ2`). For independent `a,b,c`, if
`Δ_a u`, `Δ_b v`, `Δ_c w` lie in `J²` and both `Δ_b u + Δ_a v` and `Δ_c u + Δ_a w` lie in `J³`, then
`Δ_a u ∈ J³` (`square_inJ3_of_mixed_inJ3`).
-/

@[expose] public section

namespace Erdos1162.ElementaryEightCarry

open scoped BigOperators

local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.toEquiv.symm

abbrev Vector := BitVec 3 → ZMod 2

/-- The coordinate of an XOR direction in the corresponding standard basis. -/
def coord (a : BitVec 3) (i : Fin 3) : ZMod 2 :=
  if a.getLsbD i.val then 1 else 0

/-- Translation difference for the regular elementary abelian action. -/
def delta (a : BitVec 3) (v : Vector) : Vector :=
  fun x => v (a ^^^ x) + v x

/-- Total, linear and quadratic moments of a vector on the eight labels. -/
def parity (v : Vector) : ZMod 2 :=
  ∑ x : BitVec 3, v x

def first (v : Vector) (i : Fin 3) : ZMod 2 :=
  ∑ x : BitVec 3, coord x i * v x

def second (v : Vector) (i j : Fin 3) : ZMod 2 :=
  ∑ x : BitVec 3, coord x i * coord x j * v x

/-- Vanishing of the moments of degree below one, two or three. -/
def inJ (v : Vector) : Prop :=
  parity v = 0

def inJ2 (v : Vector) : Prop :=
  inJ v ∧ ∀ i, first v i = 0

def inJ3 (v : Vector) : Prop :=
  inJ2 v ∧ ∀ i j, second v i j = 0

private theorem add_self_eq_zero (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_mul]

private theorem coord_xor (a x : BitVec 3) (i : Fin 3) :
    coord (a ^^^ x) i = coord a i + coord x i := by
  cases ha : a.getLsbD i.val <;> cases hx : x.getLsbD i.val <;>
    simp only [coord, BitVec.getLsbD_xor, ha, hx] <;> decide

private def xorEquiv (a : BitVec 3) : BitVec 3 ≃ BitVec 3 where
  toFun x := a ^^^ x
  invFun x := a ^^^ x
  left_inv x := by simp [← BitVec.xor_assoc]
  right_inv x := by simp [← BitVec.xor_assoc]

private theorem weighted_delta (a : BitVec 3) (v w : Vector) :
    (∑ x : BitVec 3, w x * delta a v x) =
      ∑ x : BitVec 3, (w (a ^^^ x) + w x) * v x := by
  simp only [delta, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  simpa [xorEquiv, ← BitVec.xor_assoc] using
    (Equiv.sum_comp (xorEquiv a) (fun x : BitVec 3 => w x * v (a ^^^ x))).symm

@[simp]
theorem parity_delta (a : BitVec 3) (v : Vector) :
    parity (delta a v) = 0 := by
  rw [parity]
  simp only [delta, Finset.sum_add_distrib]
  rw [show (∑ x : BitVec 3, v (a ^^^ x)) = ∑ x : BitVec 3, v x from
    Equiv.sum_comp (xorEquiv a) v]
  exact add_self_eq_zero _

theorem first_delta (a : BitVec 3) (v : Vector) (i : Fin 3) :
    first (delta a v) i = coord a i * parity v := by
  rw [first, weighted_delta, parity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [coord_xor, add_assoc, add_self_eq_zero, add_zero]

theorem second_delta (a : BitVec 3) (v : Vector) (i j : Fin 3) :
    second (delta a v) i j =
      coord a i * first v j + coord a j * first v i +
        coord a i * coord a j * parity v := by
  rw [second, weighted_delta]
  simp only [first, parity, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [coord_xor]
  have h := add_self_eq_zero (coord x i * coord x j)
  calc
    _ = (coord a i * (coord x j * v x) + coord a j * (coord x i * v x) +
      coord a i * coord a j * v x) + (coord x i * coord x j + coord x i * coord x j) * v x := by
        ring
    _ = _ := by rw [h, zero_mul, add_zero]

theorem first_add (v w : Vector) (i : Fin 3) :
    first (v + w) i = first v i + first w i := by
  simp [first, mul_add, Finset.sum_add_distrib]

theorem second_add (v w : Vector) (i j : Fin 3) :
    second (v + w) i j = second v i j + second w i j := by
  simp [second, mul_add, Finset.sum_add_distrib]

private def coordCode (m : Fin 3 → ZMod 2) : BitVec 3 :=
  BitVec.ofBoolListLE [decide (m 0 = 1), decide (m 1 = 1), decide (m 2 = 1)]

private theorem coord_coordCode : ∀ (m : Fin 3 → ZMod 2) (i : Fin 3),
    coord (coordCode m) i = m i := by decide +kernel

private theorem exists_nonzero_coord : ∀ a : BitVec 3,
    a ≠ 0 → ∃ i : Fin 3, coord a i ≠ 0 := by decide +kernel

private theorem scalar_of_pair_zero : ∀ (a b : BitVec 3) (p q : ZMod 2),
    a ≠ 0 → b ≠ 0 → a ≠ b →
    (∀ i, coord b i * p + coord a i * q = 0) → p = 0 := by decide +kernel

/-- In the augmentation ideal case, the mixed residue forces the square into J². -/
theorem square_inJ2_of_mixed_inJ2 (a b : BitVec 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (v w : Vector)
    (hmix : inJ2 (delta b v + delta a w)) :
    inJ2 (delta a v) := by
  have hp : parity v = 0 := by
    apply scalar_of_pair_zero a b (parity v) (parity w) ha hb hab
    intro i
    simpa only [first_add, first_delta] using hmix.2 i
  exact ⟨parity_delta a v, fun i => by rw [first_delta, hp, mul_zero]⟩

private def wedge (a b : BitVec 3) (i j : Fin 3) : ZMod 2 :=
  coord a i * coord b j + coord a j * coord b i

private def det (a b c : BitVec 3) : ZMod 2 :=
  coord a 0 * wedge b c 1 2 + coord a 1 * wedge b c 0 2 + coord a 2 * wedge b c 0 1

set_option maxRecDepth 10000 in
private theorem mem_plane_of_det_zero : ∀ a b m : BitVec 3,
    a ≠ 0 → b ≠ 0 → a ≠ b → det a b m = 0 →
    m = 0 ∨ m = a ∨ m = b ∨ m = a ^^^ b := by decide +kernel

private theorem det_repeated : ∀ a m : BitVec 3, det a a m = 0 := by decide +kernel

private theorem wedge_zero : ∀ (a : BitVec 3) (i j : Fin 3), wedge a 0 i j = 0 := by
  decide +kernel

private theorem wedge_self : ∀ (a : BitVec 3) (i j : Fin 3), wedge a a i j = 0 := by
  decide +kernel

private theorem det_of_wedge_pair (a b m n : BitVec 3)
    (h : ∀ i j, wedge b m i j + wedge a n i j = 0) : det a b m = 0 := by
  have hm (i j : Fin 3) : wedge b m i j = wedge a n i j := by
    rw [← add_zero (wedge b m i j), ← add_self_eq_zero (wedge a n i j), ← add_assoc, h, zero_add]
  simpa only [det, hm] using det_repeated a n

private theorem xor_left_cancel {a b c : BitVec 3} (h : a ^^^ b = a ^^^ c) :
    b = c := by
  simpa [← BitVec.xor_assoc] using congrArg (fun x => a ^^^ x) h

private theorem wedge_of_pair_relations (a b c m n p : BitVec 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (h₁ : ∀ i j, wedge b m i j + wedge a n i j = 0)
    (h₂ : ∀ i j, wedge c m i j + wedge a p i j = 0) :
    ∀ i j, wedge a m i j = 0 := by
  have hba : b ≠ a ^^^ c := fun h => habc (by
    simpa [← BitVec.xor_assoc] using congrArg (fun x => a ^^^ x) h)
  have hxor : a ^^^ b ≠ a ^^^ c := fun h => hbc (xor_left_cancel h)
  have hm : m = 0 ∨ m = a := by
    have hmb := mem_plane_of_det_zero a b m ha hb hab (det_of_wedge_pair a b m n h₁)
    have hmc := mem_plane_of_det_zero a c m ha hc hac (det_of_wedge_pair a c m p h₂)
    rcases hmb with h | h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
    · rcases hmc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hbc h)
      · exact False.elim (hba h)
    · rcases hmc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (habc h)
      · exact False.elim (hxor h)
  rcases hm with hm | hm
  · rw [hm]
    exact wedge_zero a
  · rw [hm]
    exact wedge_self a

private theorem parity_eq_zero_of_delta_inJ2 {a : BitVec 3} (ha : a ≠ 0) {v : Vector}
    (hv : inJ2 (delta a v)) : parity v = 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_coord a ha
  have h := hv.2 i
  rw [first_delta] at h
  have he : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide +kernel
  simpa only [he _ hi, one_mul] using h

/-- In the square of the augmentation ideal, two mixed residues force the square
into J³. The three XOR directions form a basis. -/
theorem square_inJ3_of_mixed_inJ3 (a b c : BitVec 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (u v w : Vector) (hu : inJ2 (delta a u)) (hv : inJ2 (delta b v)) (hw : inJ2 (delta c w))
    (h₁ : inJ3 (delta b u + delta a v)) (h₂ : inJ3 (delta c u + delta a w)) :
    inJ3 (delta a u) := by
  have hpu := parity_eq_zero_of_delta_inJ2 ha hu
  have hpv := parity_eq_zero_of_delta_inJ2 hb hv
  have hpw := parity_eq_zero_of_delta_inJ2 hc hw
  refine ⟨hu, ?_⟩
  have h := wedge_of_pair_relations a b c (coordCode (first u)) (coordCode (first v))
    (coordCode (first w)) ha hb hc hab hac hbc habc
  have h₁' : ∀ i j,
      wedge b (coordCode (first u)) i j + wedge a (coordCode (first v)) i j = 0 := by
    intro i j
    simpa only [wedge, coord_coordCode, second_add, second_delta, hpu, hpv, mul_zero, add_zero]
      using h₁.2 i j
  have h₂' : ∀ i j,
      wedge c (coordCode (first u)) i j + wedge a (coordCode (first w)) i j = 0 := by
    intro i j
    simpa only [wedge, coord_coordCode, second_add, second_delta, hpu, hpw, mul_zero, add_zero]
      using h₂.2 i j
  intro i j
  simpa only [wedge, coord_coordCode, second_delta, hpu, mul_zero, add_zero] using h h₁' h₂' i j

end Erdos1162.ElementaryEightCarry
