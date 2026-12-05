module

public import Erdos1162.BoundedOrbitCoarseCount
import Erdos1162.BoundedSocleNilpotentGeneration
import Erdos1162.SocleNilpotentGeneration

/-!
# Nilpotent generation of orbit-bounded soluble groups

`nilpotentGeneration` shows that a soluble permutation group of degree `b` whose orbits all have
fewer than `C` points is generated over a nilpotent subgroup by at most `2 (C!)² ((C!)! + 1) √(2b)`
elements. It combines the bounded socle induction with the generation of soluble groups of bounded
socle length over a nilpotent subgroup.
-/

public section

namespace Erdos1162.BoundedOrbitCount

/-- A soluble permutation group with all orbits of size less than `C` is generated over a
nilpotent subgroup by at most `2 * (C!)^2 * ((C!)! + 1) * √(2b)` elements in degree `b`. -/
theorem nilpotentGeneration (C : ℕ) :
    NilpotentGeneration C (2 * C.factorial ^ 2 * (C.factorial.factorial + 1)) := by
  have h := nilpotentGeneration_of_bounded_socle_induction
    isGeneratedOverNilpotent_of_hasSocleLengthAtMost C
  simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

end Erdos1162.BoundedOrbitCount
