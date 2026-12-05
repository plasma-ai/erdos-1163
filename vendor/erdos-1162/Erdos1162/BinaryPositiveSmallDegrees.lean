module

public import Erdos1162.BinaryPositiveDegreeAssembly
public import Erdos1162.DegreeEightQuotientBounds

/-!
# Normal-F bound in degree eight and reduction to degrees 16 and 32

The quotient logarithm bound holds unconditionally in degree eight (`normalFTarget_degree_eight`).
Given the excess classification in every degree above two, the Normal-F bounds in all such degrees
follow from those at degrees `16` and `32` (`normalFTarget_of_remaining_cells`).
-/

public section

namespace Erdos1162.BinaryNormalF

/-- Both ordinary Normal-F branches in degree eight are unconditional. -/
theorem normalFTarget_degree_eight : QuotientLogBoundAtDegree 8 := by
  apply normalFTarget_degree_eight_of_excess_one
  intro G hG htrans _ N hN hnonab _
  let : N.Normal := hN
  have hQ : ¬ IsMulCommutative (G ⧸ N) := fun h => hnonab h.is_comm.comm
  simpa only [HasQuotientLogBound, one_mul] using quotientLogBound_of_degree_eight hG htrans N hQ

/-- After the degree-four and degree-eight packets, the Normal-F theorem needs
only the literal degree-sixteen and degree-thirty-two packets. -/
theorem normalFTarget_of_remaining_cells
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (h16 : QuotientLogBoundAtDegree 16) (h32 : QuotientLogBoundAtDegree 32) :
    ∀ n : ℕ, 2 < n → QuotientLogBoundAtDegree n :=
  normalFTarget_of_degree_cells hprofile normalFTarget_degree_eight h16 h32

/-- info: 'Erdos1162.BinaryNormalF.normalFTarget_degree_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalFTarget_degree_eight

end Erdos1162.BinaryNormalF
