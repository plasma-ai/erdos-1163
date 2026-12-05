module

public import Erdos1162.BoundedOrbitWords
public import Erdos1162.NilpotentOrbitFamilies
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Bounded binary family count from fixed-word bounds

`BinaryFixedWordBound C A` bounds the subdirect subgroup count for products of transitive 2-groups
of positive degrees at most `C` and positive total degree `b` by `2^(b²/16 + A b log₂(b + 2) + 4)`.
Assuming this bound, `card_le` gives
`|BoundedBinaryFamily C b| ≤ 2^(b²/16 + (A + C! + 6) b log₂(b + 2))` for every `b`. If a nonnegative
fixed-word coefficient exists at cutoff `C`, the family bound also admits a nonnegative coefficient
depending only on `C`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

/-- The subgroups of a product with surjective coordinate projections. -/
abbrev SubdirectFamily {ι : Type*} (F : ι → Type*) [∀ i, Group (F i)] :=
  {S : Subgroup (∀ i, F i) // ∀ i, Function.Surjective (fun s : S => s.val i)}

/-- A bound for one unmarked word of transitive binary permutation groups.
The additive four accommodates the factor sixteen in the fixed-word estimate. -/
def BinaryFixedWordBound (C : ℕ) (A : ℝ) : Prop :=
  ∀ {t : ℕ} (X : Fin t → Type) [∀ i, Finite (X i)]
    (U : ∀ i, Subgroup (Perm (X i))) {b : ℕ},
    1 ≤ b → (∑ i, Nat.card (X i)) = b →
    (∀ i, Nonempty (X i)) → (∀ i, Nat.card (X i) ≤ C) →
    (∀ i, IsPGroup 2 (U i)) → (∀ i, IsPretransitive (U i) (X i)) →
    (Nat.card (SubdirectFamily (fun i => ↥(U i))) : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)

namespace BoundedBinaryOrbitCount

open BoundedOrbitWords

private abbrev BinaryLetter (Y : Type) (U : Subgroup (Perm Y)) := IsPGroup 2 U

private abbrev Target (C b : ℕ) :=
  Σ q : Word BinaryLetter C b, SubdirectFamily (fun i => ↥(q.2.val i))

private theorem binaryLetter_actual {C b : ℕ} (G : BoundedBinaryFamily C b)
    (i : Fin (Nat.card (orbitRel.Quotient G.val (Fin b)))) :
    BinaryLetter (Fiber (actualMap G.val) i) (restrict G.val i).range :=
  G.property.1.of_surjective (restrict G.val i).rangeRestrict
    (restrict G.val i).rangeRestrict_surjective

private noncomputable def actualTarget {C b : ℕ} (G : BoundedBinaryFamily C b) :
    Target C b :=
  ⟨actualWord G.val G.property.2 (binaryLetter_actual G),
    ⟨(actualProduct G.val).range, actualProduct_range_subdirect G.val⟩⟩

private noncomputable def recover {C b : ℕ} (s : Target C b) : Subgroup (Perm (Fin b)) :=
  s.2.val.map (realize s.1)

private theorem card_le_target (C b : ℕ) :
    Nat.card (BoundedBinaryFamily C b) ≤ Nat.card (Target C b) := by
  apply Nat.card_le_card_of_injective actualTarget
  intro G H he
  have hg : recover (actualTarget G) = G.val :=
    recover_actual G.val G.property.2 (binaryLetter_actual G)
  have hh : recover (actualTarget H) = H.val :=
    recover_actual H.val H.property.2 (binaryLetter_actual H)
  exact Subtype.ext (hg.symm.trans ((congrArg recover he).trans hh))

private theorem card_le_word_menu {C b : ℕ} {A : ℝ} (h : BinaryFixedWordBound C A) (hb : 1 ≤ b) :
    (Nat.card (Target C b) : ℝ) ≤ (Nat.card (Word BinaryLetter C b) : ℝ)*
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4) := by
  classical
  let : Fintype (Word BinaryLetter C b) := Fintype.ofFinite _
  let R := (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)
  rw [Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Word BinaryLetter C b, R := by
      apply Finset.sum_le_sum
      intro q _
      exact h (Fiber q.1.val) q.2.val hb (sum_card_fibre q.1)
        (fun i => (q.1.property i).1) (fun i => (q.1.property i).2.le)
        (fun i => (q.2.property i).2) (fun i => (q.2.property i).1)
    _ = _ := by simp [Nat.card_eq_fintype_card, R]

/-- Restore the original labels. The word menu costs at most `C! + 2` units of
`b * log₂ (b + 2)`, and the constant sixteen costs at most four more. -/
theorem card_le {C : ℕ} {A : ℝ} (h : BinaryFixedWordBound C A) (b : ℕ) :
    (Nat.card (BoundedBinaryFamily C b) : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + (A+C.factorial+6)*b*Real.logb 2 ((b:ℝ)+2)) := by
  by_cases hb0 : b = 0
  · subst b
    have hzero : Nat.card (BoundedBinaryFamily C 0) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    simpa using (show (Nat.card (BoundedBinaryFamily C 0) : ℝ) ≤ 1 by exact_mod_cast hzero)
  have hb : 1 ≤ b := by omega
  let K := C.factorial
  let L := Real.logb 2 ((b:ℝ)+2)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity),Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hnum (m : ℕ) : (((b+1)^m : ℕ) : ℝ) ≤ (2:ℝ)^((m:ℝ)*L) := by
    rw [mul_comm (m:ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [show (2:ℝ)^L = (b:ℝ)+2 from
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact_mod_cast Nat.pow_le_pow_left (show b+1 ≤ b+2 by omega) m
  have hletters : (((2^K)^b : ℕ) : ℝ) = (2:ℝ)^((K:ℝ)*b) := by
    rw [← pow_mul, ← Nat.cast_mul, Real.rpow_natCast]
    norm_cast
  have hword : (Nat.card (Word BinaryLetter C b) : ℝ) ≤
      (2:ℝ)^((2+K:ℝ)*b*L) := by
    calc
      _ ≤ (((b+1)^(2*b)*(2^K)^b : ℕ) : ℝ) := by exact_mod_cast word_card_le BinaryLetter C b
      _ ≤ (2:ℝ)^(((2*b:ℕ):ℝ)*L)*(2:ℝ)^((K:ℝ)*b) := by
        rw [Nat.cast_mul,hletters]
        exact mul_le_mul_of_nonneg_right (hnum (2*b)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ (K:ℝ)*b by positivity)]
  apply (show (Nat.card (BoundedBinaryFamily C b) : ℝ) ≤ Nat.card (Target C b)
    by exact_mod_cast card_le_target C b).trans
  apply (card_le_word_menu h hb).trans
  apply (mul_le_mul_of_nonneg_right hword (by positivity)).trans
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hbl : 1 ≤ (b:ℝ)*L := by
    simpa using mul_le_mul hbR hL zero_le_one (by positivity : (0:ℝ) ≤ (b:ℝ))
  change (2+(K:ℝ))*b*L + ((b:ℝ)^2/16+A*b*L+4) ≤
    (b:ℝ)^2/16 + (A+(K:ℝ)+6)*b*L
  nlinarith only [hbl]

end BoundedBinaryOrbitCount

/-- The bound on unmarked words reduces the physical bounded binary count to
one coefficient depending only on the cutoff. -/
theorem bounded_binary_card_of_fixed_word_count {C : ℕ}
    (h : ∃ A : ℝ, 0 ≤ A ∧ BinaryFixedWordBound C A) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℕ, (Nat.card (BoundedBinaryFamily C b) : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2)) := by
  obtain ⟨A,hA,hbound⟩ := h
  exact ⟨A+C.factorial+6,by positivity,BoundedBinaryOrbitCount.card_le hbound⟩

/-- info: 'Erdos1162.bounded_binary_card_of_fixed_word_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_binary_card_of_fixed_word_count

end Erdos1162
