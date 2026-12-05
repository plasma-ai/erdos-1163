module

public import Erdos1162.SubspaceProduct
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting binary linear maps and subspaces

The space of linear maps between finite-dimensional binary spaces `V` and `W` has
`2^(dim V * dim W)` elements (`natCard_linearMap`). For `k ≤ R`, let `A` bound the number of
injective linear maps from `𝔽₂^k` to `𝔽₂^R` whose image belongs to a specified family. The family
contains at most `4 * binaryRankCount R k * A / 2^(R * k)` subspaces of dimension `k`, where
`binaryRankCount R k` counts all such subspaces of `𝔽₂^R`
(`natCard_finrank_le_of_natCard_injective_le`).
-/

@[expose] public section

namespace Erdos1162

open Module

/-- A space of linear maps between finite-dimensional binary spaces `A` and `C` has
`2 ^ (dim A * dim C)` elements. -/
theorem natCard_linearMap {A C : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup C] [Module (ZMod 2) C] [FiniteDimensional (ZMod 2) A]
    [FiniteDimensional (ZMod 2) C] :
    Nat.card (A →ₗ[ZMod 2] C) = 2 ^ (finrank (ZMod 2) A * finrank (ZMod 2) C) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Module.finrank_linearMap, Nat.card_zmod]

/-- The product `∏_{i<k+1} (2^(k+1) - 2^i)` is `2^k (2^(k+1) - 1) ∏_{i<k} (2^k - 2^i)`. -/
private theorem prod_two_pow_sub_two_pow_succ (k : ℕ) :
    ∏ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ (k + 1) - 2 ^ i) =
      2 ^ k * (2 ^ (k + 1) - 1) * ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
  rw [Finset.prod_range_succ', pow_zero]
  have h (i : ℕ) : (2 : ℝ) ^ (k + 1) - 2 ^ (i + 1) = 2 * (2 ^ k - 2 ^ i) := by ring
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

/-- For `k ≥ 1`, `2^(k^2) (2^(k+1) + 4) ≤ 4 · 2^(k+1) ∏_{i<k} (2^k - 2^i)`: the order of
`GL_k(𝔽₂)` over `2^(k^2)` stays above `1/4 + 2^(-(k+1))`. -/
private theorem two_pow_mul_self_mul_le_prod (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (k * k) * (2 ^ (k + 1) + 4) ≤
      4 * 2 ^ (k + 1) * ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [prod_two_pow_sub_two_pow_succ]
    have hN : (4 : ℝ) ≤ 2 ^ (k + 1) := by
      calc
        (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsq : (2 : ℝ) ^ ((k + 1) * (k + 1)) = 2 ^ (k * k) * 2 ^ k * 2 ^ (k + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    rw [hsq, pow_succ 2 (k + 1)]
    have ha : (0 : ℝ) ≤ 2 ^ (k * k) := by positivity
    have hc : (0 : ℝ) ≤ 2 ^ k := by positivity
    have h₁ := mul_le_mul_of_nonneg_left ih
      (by nlinarith : (0 : ℝ) ≤ 2 * 2 ^ k * (2 ^ (k + 1) - 1))
    have h₂ := mul_nonneg (mul_nonneg ha hc) (sub_nonneg.mpr hN)
    nlinarith [h₁, h₂]

/-- The number `∏_{i<k} (2^k - 2^i)` of ordered bases of `𝔽₂^k` is at least `2^(k^2) / 4`. -/
private theorem two_pow_mul_self_le_four_mul_prod (k : ℕ) :
    2 ^ (k * k) ≤ 4 * ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hcast : ((∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
    rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => ((2 ^ k - 2 ^ i : ℕ) : ℝ))]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hi).le)]
    push_cast
    rfl
  have h := two_pow_mul_self_mul_le_prod k hk
  have hN : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have hG : (2 : ℝ) ^ (k * k) ≤ 4 * ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
    apply le_of_mul_le_mul_right _ hN
    nlinarith [h]
  rw [← hcast] at hG
  exact_mod_cast hG

/-- For `k ≤ R`, a family of `k`-dimensional subspaces of `𝔽₂^R` has at most
`4 [R k]₂ A / 2^(R k)` members when at most `A` injective linear maps `𝔽₂^k → 𝔽₂^R` have their
image in the family. Each `k`-dimensional subspace is the image of `|GL_k(𝔽₂)| ≥ 2^(k^2) / 4` injective maps. -/
theorem natCard_finrank_le_of_natCard_injective_le {R k : ℕ} (hk : k ≤ R)
    (P : Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) (A : ℝ)
    (hA : (Nat.card {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
      Function.Injective φ ∧ P (LinearMap.range φ)} : ℝ) ≤ A) :
    (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
      finrank (ZMod 2) U = k ∧ P U} : ℝ) ≤ 4 * binaryRankCount R k * A / 2 ^ (R * k) := by
  classical
  let Y := {U : Submodule (ZMod 2) (Fin R → ZMod 2) // finrank (ZMod 2) U = k ∧ P U}
  let X := {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
    Function.Injective φ ∧ P (LinearMap.range φ)}
  let I (U : Y) := {w : Fin k → U.1 // LinearIndependent (ZMod 2) w}
  obtain ⟨G, hG⟩ : ∃ G, G = ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) := ⟨_, rfl⟩
  have hI (U : Y) : Nat.card (I U) = G := by
    have h := card_linearIndependent (K := ZMod 2) (V := U.1) (k := k) U.2.1.ge
    simpa only [ZMod.card, U.2.1, ← hG] using h
  have hspan (U : Y) (w : I U) :
      Submodule.span (ZMod 2) (Set.range (U.1.subtype ∘ w.1)) = U.1 := by
    have hw := w.2.map' U.1.subtype U.1.ker_subtype
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (w.1 i).2
    · rw [finrank_span_eq_card hw, Fintype.card_fin, U.2.1]
  let toX (p : Σ U : Y, I U) : X :=
    ⟨Fintype.linearCombination (ZMod 2) (p.1.1.subtype ∘ p.2.1),
      (p.2.2.map' _ p.1.1.ker_subtype).fintypeLinearCombination_injective,
      by rw [Fintype.range_linearCombination, hspan]; exact p.1.2.2⟩
  have htoX : Function.Injective toX := by
    rintro ⟨U, w⟩ ⟨U', w'⟩ h
    have hφ : Fintype.linearCombination (ZMod 2) (U.1.subtype ∘ w.1) =
        Fintype.linearCombination (ZMod 2) (U'.1.subtype ∘ w'.1) := congrArg Subtype.val h
    have hUU' : U = U' := by
      apply Subtype.ext
      rw [← hspan U w, ← hspan U' w', ← Fintype.range_linearCombination,
        ← Fintype.range_linearCombination, hφ]
    subst hUU'
    have hww' : w = w' := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      simpa [Fintype.linearCombination_apply_single] using LinearMap.congr_fun hφ (Pi.single i 1)
    subst hww'
    rfl
  have : Finite ((Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)) := Module.finite_of_finite (ZMod 2)
  have hcount : Nat.card Y * G ≤ Nat.card X := by
    let : Fintype Y := Fintype.ofFinite Y
    calc
      Nat.card Y * G = ∑ U : Y, Nat.card (I U) := by
        rw [Finset.sum_congr rfl (fun U _ => hI U), Finset.sum_const, Finset.card_univ,
          smul_eq_mul, Nat.card_eq_fintype_card]
      _ = Nat.card (Σ U : Y, I U) := Nat.card_sigma.symm
      _ ≤ Nat.card X := Nat.card_le_card_of_injective toX htoX
  have hpow : 2 ^ (R * k) ≤ binaryRankCount R k * (4 * G) := by
    calc
      2 ^ (R * k) = 2 ^ ((R - k) * k) * 2 ^ (k * k) := by
        rw [← pow_add, ← add_mul, Nat.sub_add_cancel hk]
      _ ≤ binaryRankCount R k * (4 * G) :=
        Nat.mul_le_mul (pow_le_binaryRankCount R k hk) (hG ▸ two_pow_mul_self_le_four_mul_prod k)
  have hY : (Nat.card Y : ℝ) * G ≤ A :=
    le_trans (by exact_mod_cast hcount) hA
  have hpow' : (2 : ℝ) ^ (R * k) ≤ binaryRankCount R k * (4 * G) := by exact_mod_cast hpow
  rw [le_div_iff₀ (by positivity)]
  calc
    (Nat.card Y : ℝ) * 2 ^ (R * k) ≤ Nat.card Y * (binaryRankCount R k * (4 * G)) :=
      mul_le_mul_of_nonneg_left hpow' (by positivity)
    _ = 4 * binaryRankCount R k * (Nat.card Y * G) := by ring
    _ ≤ 4 * binaryRankCount R k * A := mul_le_mul_of_nonneg_left hY (by positivity)

end Erdos1162
