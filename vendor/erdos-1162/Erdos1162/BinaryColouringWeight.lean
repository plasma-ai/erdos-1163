module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Fixed-colouring mass of binary wreath products

`mass ρ` counts pairs of a label and a binary colouring fixed by its permutation. For a finite group
`D` acting on a finite set `X`, let `a` be the mass of that action. `wreath_mass` gives mass
`a² + |D| a` for the regular wreath product action on two copies of `X`, and `mass_arithmetic_step`
shows that `3a ≤ 2 · 3^m` and `3g ≤ 3^m` imply `3(a² + g a) ≤ 2 · 3^(2m)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Equiv
open scoped BigOperators

namespace Erdos1162.BinaryColouringWeight

abbrev Bit := Multiplicative (ZMod 2)

/-- Colourings invariant under the given point permutation. -/
abbrev Fixed {X : Type*} (p : X → X) :=
  {c : X → Bool // ∀ x, c (p x) = c x}

/-- Count pairs consisting of a permutation label and one of its fixed colourings. -/
def mass {G X : Type*} (ρ : G → Perm X) : ℕ :=
  Nat.card (Σ g : G, Fixed (ρ g))

theorem mass_eq_sum {G X : Type*} [Fintype G] [Finite X] (ρ : G → Perm X) :
    mass ρ = ∑ g : G, Nat.card (Fixed (ρ g)) :=
  Nat.card_sigma

private def other : Bit := Multiplicative.ofAdd (1 : ZMod 2)

private theorem bit_cases : ∀ b : Bit, b = 1 ∨ b = other := by decide +kernel

private theorem other_ne_one : other ≠ 1 := by decide +kernel

private theorem other_mul_other : other * other = 1 := by decide +kernel

private def twoValues (D : Type*) : (Bit → D) ≃ D × D where
  toFun a := (a 1, a other)
  invFun ab b := if b = 1 then ab.1 else ab.2
  left_inv a := by
    funext b
    rcases bit_cases b with rfl | rfl
    · simp
    · simp [other_ne_one]
  right_inv ab := by simp [other_ne_one]

variable {D X : Type*} [Group D] [MulAction D X]

private def preserveColourings (a : Bit → D) :
    Fixed (RegularWreathProduct.toPerm D Bit X (⟨a, 1⟩ : D ≀ᵣ Bit)) ≃
      Fixed (fun x : X => a 1 • x) × Fixed (fun x : X => a other • x) where
  toFun c := (⟨fun x => c.val (x, 1), fun x => by
    have h := c.property (x, 1)
    simpa only [RegularWreathProduct.toPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply,
      RegularWreathProduct.smul_def, one_mul] using h⟩,
    ⟨fun x => c.val (x, other), fun x => by
    have h := c.property (x, other)
    simpa only [RegularWreathProduct.toPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply,
      RegularWreathProduct.smul_def, one_mul] using h⟩)
  invFun cs := ⟨fun x => if x.2 = 1 then cs.1.val x.1 else cs.2.val x.1, fun x => by
    rcases x with ⟨x, b⟩
    change (if (1 : Bit) * b = 1 then cs.1.val (a (1 * b) • x) else
      cs.2.val (a (1 * b) • x)) = if b = 1 then cs.1.val x else cs.2.val x
    rcases bit_cases b with rfl | rfl
    · simpa only [one_mul, ite_eq_left (show (1 : Bit) = 1 from rfl), ite_true] using cs.1.property x
    · simpa only [one_mul, ite_eq_right other_ne_one] using cs.2.property x⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    rcases x with ⟨x, b⟩
    rcases bit_cases b with rfl | rfl
    · rfl
    · change (if other = (1 : Bit) then c.val (x, 1) else c.val (x, other)) = c.val (x, other)
      rw [ite_eq_right other_ne_one]
  right_inv cs := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · rfl
    · change (if other = (1 : Bit) then cs.1.val x else cs.2.val x) = cs.2.val x
      rw [ite_eq_right other_ne_one]

/-- For an element swapping the two halves, the first half determines
the colouring on the second, and it is fixed by the product of cross maps. -/
private def swapColourings (a : Bit → D) :
    Fixed (RegularWreathProduct.toPerm D Bit X (⟨a, other⟩ : D ≀ᵣ Bit)) ≃
      Fixed (fun x : X => (a 1 * a other) • x) where
  toFun c := ⟨fun x => c.val (x, 1), fun x => by
    have h1 := c.property (x, 1)
    have h2 := c.property (a other • x, other)
    simp only [RegularWreathProduct.toPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply, RegularWreathProduct.smul_def,
      mul_one, other_mul_other] at h1 h2
    simpa only [mul_smul] using h2.trans h1⟩
  invFun c := ⟨fun x => if x.2 = 1 then c.val x.1 else c.val (a 1 • x.1), fun x => by
    rcases x with ⟨x, b⟩
    change (if other * b = 1 then c.val (a (other * b) • x) else
      c.val (a 1 • (a (other * b) • x))) = if b = 1 then c.val x else c.val (a 1 • x)
    rcases bit_cases b with rfl | rfl
    · simpa only [mul_one, ite_eq_right other_ne_one, ite_eq_left (show (1 : Bit) = 1 from rfl), ite_true, mul_smul] using c.property x
    · simp only [other_mul_other, ite_true, ite_eq_right other_ne_one]⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    rcases x with ⟨x, b⟩
    rcases bit_cases b with rfl | rfl
    · rfl
    · have h := c.property (x, other)
      change (if other = (1 : Bit) then c.val (x, 1) else c.val (a 1 • x, 1)) = c.val (x, other)
      rw [ite_eq_right other_ne_one]
      simpa only [RegularWreathProduct.toPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply,
        RegularWreathProduct.smul_def, other_mul_other] using h
  right_inv c := by
    apply Subtype.ext
    funext x
    rfl

private theorem sum_bit (f : Bit → ℕ) [Fintype Bit] :
    (∑ b, f b) = f 1 + f other := by
  classical
  have ht : (Finset.univ : Finset Bit) = {1, other} := by
    ext b
    rcases bit_cases b with rfl | rfl <;> simp
  rw [ht, Finset.sum_insert (by simpa only [Finset.mem_singleton] using other_ne_one.symm),
    Finset.sum_singleton]

/-- The unordered two-half recurrence for the sum of fixed-colouring counts. -/
theorem wreath_mass [Finite D] [Finite X] :
    mass (RegularWreathProduct.toPerm D Bit X) =
      mass (MulAction.toPermHom D X)^2 + Nat.card D * mass (MulAction.toPermHom D X) := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let : Fintype Bit := Fintype.ofFinite Bit
  let : Fintype (D ≀ᵣ Bit) := Fintype.ofFinite (D ≀ᵣ Bit)
  let w (d : D) := Nat.card (Fixed (fun x : X => d • x))
  let wW (g : D ≀ᵣ Bit) := Nat.card (Fixed (RegularWreathProduct.toPerm D Bit X g))
  have hbase : mass (MulAction.toPermHom D X) = ∑ d : D, w d := mass_eq_sum _
  have hhalf (a : Bit → D) :
      (∑ b : Bit, wW ⟨a, b⟩) = w (a 1) * w (a other) + w (a 1 * a other) := by
    rw [sum_bit]
    congr 1
    · rw [show wW ⟨a, 1⟩ = Nat.card (Fixed (fun x : X => a 1 • x) ×
          Fixed (fun x : X => a other • x)) from Nat.card_congr (preserveColourings a)]
      exact Nat.card_prod _ _
    · exact Nat.card_congr (swapColourings a)
  have hright (a : D) : (∑ b : D, w (a * b)) = ∑ b : D, w b :=
    Equiv.sum_comp (Equiv.mulLeft a) w
  calc
    _ = ∑ g : D ≀ᵣ Bit, wW g := mass_eq_sum _
    _ = ∑ ab : (Bit → D) × Bit, wW ⟨ab.1, ab.2⟩ :=
      Fintype.sum_equiv (RegularWreathProduct.equivProd D Bit) _ _ fun _ => rfl
    _ = ∑ a : Bit → D, (w (a 1) * w (a other) + w (a 1 * a other)) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => hhalf a
    _ = ∑ ab : D × D, (w ab.1 * w ab.2 + w (ab.1 * ab.2)) :=
      Fintype.sum_equiv (twoValues D) _ _ fun _ => rfl
    _ = _ := by
      rw [hbase, Nat.card_eq_fintype_card, Fintype.sum_prod_type]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hright]
      rw [← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Nat.nsmul_eq_mul, pow_two]

/-- A single doubling step for the fixed-colouring upper bound. -/
theorem mass_arithmetic_step {a g m : ℕ} (ha : 3 * a ≤ 2 * 3^m) (hg : 3 * g ≤ 3^m) :
    3 * (a^2 + g*a) ≤ 2 * 3^(2*m) := by
  have hs : a + g ≤ 3^m := by omega
  calc
    _ = (3*a) * (a+g) := by ring
    _ ≤ (2*3^m) * 3^m := Nat.mul_le_mul ha hs
    _ = _ := by rw [show 2*m = m+m by omega, pow_add]; ring

end Erdos1162.BinaryColouringWeight
