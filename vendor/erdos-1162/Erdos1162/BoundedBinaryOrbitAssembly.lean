module

public import Erdos1162.BoundedBinaryOrbitReduction
public import Erdos1162.PrimeOriginalMinimalBlock
public import Erdos1162.WidePairOrbitForward
import Mathlib.Tactic.NormNum

/-!
# Assembly of the bounded binary family forward bound

A bounded wide binary orbit has a minimal block of size two and hence belongs to the bounded
wide-pair family. Assume `|Sub(S_n)| ≤ 2^((1/16 + δ)n²)` for every `δ > 0` and all sufficiently
large `n`. If the part of `NativeBoundedBinaryError W` with a noncritical eight-point orbit and
neither a short nor a central binary axis satisfies every even inverse-polynomial forward bound,
`native_bounded_binary_polynomial_of_eight_residue` gives those forward bounds for the whole family.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction

namespace Erdos1162

/-- The actual stabilizer of a wide binary orbit has a prime-index cover,
so the orbit belongs to the marked pair family at the same cutoff. -/
theorem HasBoundedWideBinaryOrbit.hasBoundedWidePairOrbit {n W : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : HasBoundedWideBinaryOrbit W H) : HasBoundedWidePairOrbit W H := by
  obtain ⟨w,U,u,hw,ht,hb,hu⟩ := hH
  let := ht
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x : Fin w.val := ⟨0,by omega⟩
  obtain ⟨B,hB,hf⟩ := exists_prime_original_minimal_block hb x (by rw [Nat.card_fin]; omega)
  exact has_bounded_wide_pair_orbit_of_induced x hB hf (by omega) w.isLt u hu

/-- The coarse ordinary count supplies the wide pair row, leaving the
noncritical eight-point residue in the bounded binary family. -/
theorem native_bounded_binary_polynomial_of_eight_residue (W : ℕ)
    (height : EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H ∧
      HasNoncriticalBinaryEightOrbit H ∧ ¬ HasShortAxisEight H ∧ ¬ HasCentralBinaryAxisEight H))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H) := by
  apply native_bounded_binary_polynomial_of_marked_orbit_rows W height
  obtain ⟨K,hK,hrow⟩ := bounded_wide_pair_orbit_forward_row W hcoarse
  have hWide : EvenFamilyPolynomialForwardBound (fun _ H => HasBoundedWidePairOrbit W H) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := K) (c := 1/256)
      hK (by norm_num)
    filter_upwards [hrow] with n hrow
    exact fun _ => hrow
  exact hWide.mono fun _ _ _ h => h.hasBoundedWidePairOrbit

/-- info: 'Erdos1162.native_bounded_binary_polynomial_of_eight_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_bounded_binary_polynomial_of_eight_residue

end Erdos1162
