module

public import Erdos1162.BinaryFixedWordNormalF32
public import Erdos1162.NineImprimitiveOddRecognition
public import Erdos1162.NinePrimitiveTwoPrimeExclusion
public import Erdos1162.SmallPrimeOrbitForwardBounds
public import Erdos1162.TransitiveSixOdd
public import Erdos1162.TransitiveTenDeletion
import all Erdos1162.FiveActionDeletion
import Mathlib.Tactic.NormNum

/-!
# Forward bounds for small transitive orbit widths

The subgroups with a transitive nine-point orbit satisfy the even and odd polynomial forward bounds
(`transitive_nine_polynomial`), combining the primitive and imprimitive cases. For the widths
`smallTransitiveOrbitWidths = {5, 6, 7, 9, 10, 11}`, `small_transitive_orbit_polynomial` gives the
even polynomial forward bound for subgroups with a transitive orbit of one of these widths, and the
odd one when the even remainder has polynomial forward bounds.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The primitive and imprimitive rows together count every marked nine-point
orbit in both ambient parities. -/
theorem transitive_nine_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 9 H) ∧
      OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 9 H) := by
  obtain ⟨C,hC,hrow⟩ := primitive_nine_forward_row ordinary_coarse_count
  have hrate : (0:ℝ) < 1/256 := by norm_num
  have heven := EvenFamilyPolynomialForwardBound.of_exponential_average hC hrate
    (hrow.mono fun _ h _ => h)
  have hodd := exponential_average_odd_polynomial hC hrate (hrow.mono fun _ h _ => h)
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n))) (h : HasTransitiveOrbit 9 H) :
      HasPrimitiveNineOrbit H ∨ HasNineImprimitiveOrbit H := by
    obtain ⟨U,ht,u,hu⟩ := h
    by_cases hp : IsPreprimitive U (Fin 9)
    · exact Or.inl ⟨U,hp,u,hu⟩
    · exact Or.inr ⟨U,⟨ht,hp⟩,u,hu⟩
  exact ⟨(heven.union nine_imprimitive_orbit_even_polynomial).mono (fun n _ => hmark n),
    (hodd.union nine_imprimitive_orbit_odd_polynomial).mono (fun n _ => hmark n)⟩

/-- The small transitive widths with a complete count in both ambient parities. -/
def smallTransitiveOrbitWidths : Finset ℕ := {5,6,7,9,10,11}

private theorem transitive_polynomial_at_small_width {w : ℕ} (hw : w ∈ smallTransitiveOrbitWidths) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit w H) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit w H)) := by
  simp only [smallTransitiveOrbitWidths,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact transitive_five_polynomial
  · exact ⟨transitive_six_even_polynomial,transitive_six_odd_polynomial⟩
  · exact transitive_seven_polynomial
  · exact ⟨transitive_nine_polynomial.1,fun _ => transitive_nine_polynomial.2⟩
  · exact ⟨transitive_ten_even_polynomial,transitive_ten_odd_polynomial⟩
  · exact transitive_eleven_polynomial

/-- The complete transitive rows at the listed widths can be summed with the
even predecessor estimate as the only input to the odd count. -/
theorem small_transitive_orbit_polynomial :
    EvenFamilyPolynomialForwardBound
      (fun _ H => ∃ w ∈ smallTransitiveOrbitWidths, HasTransitiveOrbit w H) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound
        (fun _ H => ∃ w ∈ smallTransitiveOrbitWidths, HasTransitiveOrbit w H)) := by
  let T := ↥smallTransitiveOrbitWidths
  let P (w : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := HasTransitiveOrbit w.val H
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n)))
      (h : ∃ w ∈ smallTransitiveOrbitWidths, HasTransitiveOrbit w H) : ∃ w : T, P w n H := by
    obtain ⟨w,hw,h⟩ := h
    exact ⟨⟨w,hw⟩,h⟩
  exact ⟨(even_family_polynomial_exists_finite P
    (fun w => (transitive_polynomial_at_small_width w.property).1)).mono (fun n _ => hmark n),
    fun heven => (odd_family_polynomial_exists_finite P
      (fun w => (transitive_polynomial_at_small_width w.property).2 heven)).mono (fun n _ => hmark n)⟩

end Erdos1162

/-- info: 'Erdos1162.small_transitive_orbit_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.small_transitive_orbit_polynomial
