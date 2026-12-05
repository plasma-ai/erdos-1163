module

public import Erdos1162.BinaryExtraspecialNormalFEnvelopes

/-!
# Unit-cost axis check for the extraspecial catalogue

Defines `unitDerivedBits k a`, the exponent difference of the axis sizes, and
`unitCenterBits d = min 4 (8 - d)`. `unitAxisCheck` verifies for every pair of catalogue axes
`a ≤ k` that, apart from the zero and constant axes in the full kernel, the derived and central
budgets satisfy `d + z ≤ 8` and `z ≤ 4`, together with a variant allowing a nontrivial top image of
the denominator; `fullMask_fourteen` records that row fourteen is the full space.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

/-- The exact kernel exponent difference is the derived-group budget
before accounting for a possible nontrivial top image of the denominator. -/
def unitDerivedBits (k a : Fin 15) : ℕ := (axisCodeCount k).log2 - (axisCodeCount a).log2

/-- Allocate the remaining unit budget to the center, up to four bits. -/
def unitCenterBits (d : ℕ) : ℕ := min 4 (8 - d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem unitAxisCheck (k a : Fin 15) :
    moduleMask a ||| moduleMask k = moduleMask k →
    let d := unitDerivedBits k a
    let z := unitCenterBits d
    let dt := d - 1
    let zt := unitCenterBits dt
    ((k = 14 ∧ (a = 0 ∨ a = 1)) ∨
      (axisCodeCount k ≤ axisCodeCount a * 2^d ∧
      (carryFixedCodes k a).length * (axisTrivialCentralWords k a).length ≤ axisCodeCount a * 2^z ∧
      d + z ≤ 8 ∧ z ≤ 4)) ∧
    (axisCodeCount k ≤ 2 * axisCodeCount a * 2^dt ∧
      ((carryFixedCodes k a).length * (axisTrivialWords k a).length ≤ 2 * axisCodeCount a * 2^zt ∨
        4 * axisCodeCount k ≤ axisCodeCount a * 2^zt) ∧
      dt + zt ≤ 8 ∧ zt ≤ 4) := by
  revert k a
  decide +kernel

/-- The largest catalog row is the full eight-coordinate flip space. -/
theorem fullMask_fourteen : ∀ v : BitVec 8, inMask (moduleMask 14) v = true := by
  have h : ∀ v : Fin 256, inMask (moduleMask 14) (BitVec.ofFin v) = true := by
    decide +kernel
  intro v
  simpa using h v.toFin

end Erdos1162.ExtraspecialBinaryModule
