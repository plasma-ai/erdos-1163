module

public import Erdos1162.FullQuartetKleinCentralizer
public import Erdos1162.TwoQuartetKleinMinimal

/-!
# Structure of the Klein translation kernel for two quartets

`two_quartet_independent_klein_kernel_structure`: for a transitive group with two minimal blocks of
four points, full translation coordinates and distinct cubic coordinate kernels, the translation
kernel is a minimal normal subgroup and contains its own centralizer.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- Independent rotations make the entire translation kernel minimal normal.
When all translation tuples occur, the kernel is also self-centralizing. -/
theorem two_quartet_independent_klein_kernel_structure
    {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (hblocks : Nat.card (blockSystem U B) = 2)
    (hfull : Function.Surjective (quartetTranslationCoordinates U hB hsize))
    (hind : TwoQuartetIndependentCubic U hB hsize) :
    let V := quartetTranslationKernel U hB hsize
    (∀ N : Subgroup U, N.Normal → N ≤ V → N = ⊥ ∨ N = V) ∧
    (∀ a : U, (∀ v ∈ V, a*v=v*a) → a ∈ V) :=
  ⟨two_quartet_independent_klein_kernel_minimal U hB hsize hblocks hind,
    full_quartet_klein_kernel_self_centralizing U hB hsize hfull⟩

/-- info: 'Erdos1162.two_quartet_independent_klein_kernel_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_independent_klein_kernel_structure

end Erdos1162
