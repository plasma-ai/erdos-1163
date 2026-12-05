module

public import Erdos1162.QuartetPairing
public import Erdos1162.ThreePairEmbedding
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-!
# Binary core of the product of A_4 with a group of order two

In `A_4 × C₂`, `threePairAlternatingCore` is the kernel of the product group's action on the three
pairings of four points via projection to `A_4`. The core has exponent two, contains every cube in
the product and contains its centralizer. The character `threePairAlternatingCharacter` adds a Klein
character to the central coordinate, and its conjugates have trivial common kernel
(`threePairAlternatingCharacter_separates`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

abbrev ThreePairAlternatingProduct := alternatingGroup (Fin 4) × Multiplicative (ZMod 2)

/-- The pairing action retains the ternary quotient of the alternating component. -/
abbrev threePairAlternatingCoreHom : ThreePairAlternatingProduct →* Perm (Fin 3) :=
  quartetPairingOnFour.comp ((alternatingGroup (Fin 4)).subtype.comp (MonoidHom.fst ..))

abbrev threePairAlternatingCore : Subgroup ThreePairAlternatingProduct :=
  threePairAlternatingCoreHom.ker

private def doubleSwapOne : Perm (Fin 4) := swap 0 1 * swap 2 3
private def doubleSwapTwo : Perm (Fin 4) := swap 0 2 * swap 1 3
private def ternaryCycle : Perm (Fin 4) := swap 0 1 * swap 1 2

private theorem doubleSwapOne_sign : Perm.sign doubleSwapOne = 1 := by decide +kernel
private theorem doubleSwapTwo_sign : Perm.sign doubleSwapTwo = 1 := by decide +kernel
private theorem ternaryCycle_sign : Perm.sign ternaryCycle = 1 := by decide +kernel

private theorem doubleSwapOne_pairing : quartetPairingOnFour doubleSwapOne = 1 := by decide +kernel
private theorem doubleSwapTwo_pairing : quartetPairingOnFour doubleSwapTwo = 1 := by decide +kernel

private theorem square_of_pairing_identity :
    ∀ g : Perm (Fin 4), quartetPairingOnFour g = 1 → g^2 = 1 := by
  decide +kernel

private theorem cube_pairing_of_even :
    ∀ g : Perm (Fin 4), Perm.sign g = 1 → quartetPairingOnFour (g^3) = 1 := by
  decide +kernel

private theorem pairing_of_centralizes_double_swaps :
    ∀ g : Perm (Fin 4), doubleSwapOne*g = g*doubleSwapOne →
      doubleSwapTwo*g = g*doubleSwapTwo → quartetPairingOnFour g = 1 := by
  decide +kernel

def threePairKleinBit (g : Perm (Fin 4)) : ZMod 2 :=
  if g 0 = 0 ∨ g 0 = 1 then 0 else 1

private theorem kleinBit_mul :
    ∀ g h : Perm (Fin 4), quartetPairingOnFour g = 1 → quartetPairingOnFour h = 1 →
      threePairKleinBit (g*h) = threePairKleinBit g + threePairKleinBit h := by
  decide +kernel

private theorem separates_three_cycle_at_zero :
    ∀ g : Perm (Fin 4), quartetPairingOnFour g = 1 → threePairKleinBit g = 0 →
      threePairKleinBit (ternaryCycle*g*ternaryCycle⁻¹) = 0 → g = 1 := by
  decide +kernel

private theorem excludes_three_cycle_at_one :
    ∀ g : Perm (Fin 4), quartetPairingOnFour g = 1 →
      threePairKleinBit g + 1 = 0 →
      threePairKleinBit (ternaryCycle*g*ternaryCycle⁻¹) + 1 = 0 →
      threePairKleinBit (ternaryCycle⁻¹*g*ternaryCycle) + 1 ≠ 0 := by
  decide +kernel

/-- The actual binary kernel has exponent two. -/
theorem threePairAlternatingCore_square (x : threePairAlternatingCore) : x^2 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact square_of_pairing_identity x.val.1.val x.property
  · exact (show ∀ a : Multiplicative (ZMod 2), a^2 = 1 by decide +kernel) x.val.2

/-- Every cube lies in the actual binary kernel. -/
theorem threePairAlternatingCore_contains_cube (x : ThreePairAlternatingProduct) :
    x^3 ∈ threePairAlternatingCore :=
  cube_pairing_of_even x.1.val (Perm.mem_alternatingGroup.mp x.1.property)

/-- An element centralizing the actual binary kernel belongs to it. -/
theorem threePairAlternatingCore_centralizer_le :
    Subgroup.centralizer (threePairAlternatingCore : Set ThreePairAlternatingProduct) ≤
      threePairAlternatingCore := by
  let a : ThreePairAlternatingProduct :=
    (⟨doubleSwapOne, Perm.mem_alternatingGroup.mpr doubleSwapOne_sign⟩,1)
  let b : ThreePairAlternatingProduct :=
    (⟨doubleSwapTwo, Perm.mem_alternatingGroup.mpr doubleSwapTwo_sign⟩,1)
  intro g hg
  have ha := Subgroup.mem_centralizer_iff.mp hg a doubleSwapOne_pairing
  have hb := Subgroup.mem_centralizer_iff.mp hg b doubleSwapTwo_pairing
  exact pairing_of_centralizes_double_swaps g.1.val
    (congrArg (fun x : ThreePairAlternatingProduct => x.1.val) ha)
    (congrArg (fun x : ThreePairAlternatingProduct => x.1.val) hb)

/-- Add one Klein character to the central binary coordinate. -/
def threePairAlternatingCharacter : threePairAlternatingCore →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (threePairKleinBit x.val.1.val + x.val.2.toAdd)
  map_one' := by decide +kernel
  map_mul' x y := congrArg Multiplicative.ofAdd (show
      threePairKleinBit (x.val.1.val*y.val.1.val) + (x.val.2.toAdd+y.val.2.toAdd) =
        (threePairKleinBit x.val.1.val+x.val.2.toAdd) + (threePairKleinBit y.val.1.val+y.val.2.toAdd) from by
    rw [kleinBit_mul x.val.1.val y.val.1.val x.property y.property]
    abel)

/-- Three conjugates of the binary character distinguish every kernel element. -/
theorem threePairAlternatingCharacter_separates (x : threePairAlternatingCore)
    (hx : ∀ q : ThreePairAlternatingProduct,
      threePairAlternatingCharacter (MulAut.conjNormal q x) = 1) : x = 1 := by
  let t : ThreePairAlternatingProduct :=
    (⟨ternaryCycle,Perm.mem_alternatingGroup.mpr ternaryCycle_sign⟩,1)
  have h₀ := congrArg Multiplicative.toAdd (hx 1)
  have h₁ := congrArg Multiplicative.toAdd (hx t)
  have h₂ := congrArg Multiplicative.toAdd (hx t⁻¹)
  change threePairKleinBit (1*x.val.1.val*1⁻¹) +
    ((1:Multiplicative (ZMod 2))*x.val.2*1⁻¹).toAdd = 0 at h₀
  change threePairKleinBit (ternaryCycle*x.val.1.val*ternaryCycle⁻¹) +
    ((1:Multiplicative (ZMod 2))*x.val.2*1⁻¹).toAdd = 0 at h₁
  change threePairKleinBit (ternaryCycle⁻¹*x.val.1.val*(ternaryCycle⁻¹)⁻¹) +
    ((1:Multiplicative (ZMod 2))⁻¹*x.val.2*((1:Multiplicative (ZMod 2))⁻¹)⁻¹).toAdd = 0 at h₂
  simp only [inv_one,one_mul,mul_one,inv_inv] at h₀ h₁ h₂
  have hbit : x.val.2.toAdd = 0 ∨ x.val.2.toAdd = 1 := by
    obtain ⟨a,ha⟩ := (ZMod.finEquiv 2).surjective x.val.2.toAdd
    rw [← ha]
    fin_cases a <;> decide +kernel
  rcases hbit with hc | hc
  · have hK := separates_three_cycle_at_zero x.val.1.val x.property
      (by simpa only [hc,add_zero] using h₀) (by simpa only [hc,add_zero] using h₁)
    apply Subtype.ext
    apply Prod.ext (Subtype.ext hK)
    change x.val.2 = (1 : Multiplicative (ZMod 2))
    exact Multiplicative.toAdd.injective hc
  · rw [hc] at h₀ h₁ h₂
    exact (excludes_three_cycle_at_one x.val.1.val x.property h₀ h₁ h₂).elim

end Erdos1162
