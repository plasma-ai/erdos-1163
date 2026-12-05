module

public import Erdos1162.BinaryExtraspecialNormalFEnvelopes
public import Erdos1162.FastMaskComplete

/-!
# Checked data for the rank-five high-top kernels

Defines the three top and kernel choices that can have ordinary rank five (`RankFivePair`), their
derived mask (`derivedMask`), the words of a top row (`topWords`) and a test of a kernel basis for
stability and for displacements in the extraspecial augmentation (`kernelRowTest`). For the four
large top rows, a kernel row of size four times its augmentation that passes the test is a rank-five
pair (`rankFivePairCheck`), and every axis code count is at most four times its augmentation count
(`extraspecial_head_le_two_check`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.BinaryHighTop

open Equiv TreeSylowEight ExtraspecialBinaryModule

/-- The three actual top and kernel choices that can have ordinary rank five. -/
def RankFivePair (m : Mask) (k : Fin 15) : Prop :=
  (m = 260215927645423530883757052741940396995 ∧ (k = 5 ∨ k = 13)) ∨
    (m = 338953159128644469015403805423079260415 ∧ k = 9)

instance (m : Mask) (k : Fin 15) : Decidable (RankFivePair m k) := by
  unfold RankFivePair
  infer_instance

/-- The derived mask for the two retained large tops. -/
def derivedMask (m : Mask) : Mask :=
  if m == 260215927645423530883757052741940396995 then
    1329228075014292035354524727149330433 else 86399824875850095165929402499669688385

/-- The words present in a literal binary-tree top row. -/
def topWords (m : Mask) : List (Fin 128) :=
  (List.finRange 128).filter fun w => m.getLsbD w.val

theorem mem_topWords (m : Mask) (w : Fin 128) :
    w ∈ topWords m ↔ m.getLsbD w.val = true := by simp [topWords]

/-- Test the kernel basis for stability and for displacements in the extraspecial augmentation. -/
def kernelRowTest (m : Mask) (k : Fin 15) : Bool :=
  (topWords m).all fun w => (moduleBasis k).all fun a =>
    inMask (moduleMask k) (actWord w a) &&
      inMask (augmentationMask k) (actWord w a ^^^ a)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem rankFivePairCheck (m : Mask)
    (hm : m ∈ [259512229402444357352478392854987422915,
      260215927645423530883757052741940396995,338953159128644469015403805423079260415,
      340282366920938463463374607431768211455]) (k : Fin 15)
    (hsize : axisCodeCount k = 4 * axisAugmentationCount k) (htest : kernelRowTest m k = true) :
    RankFivePair m k := by
  let data : List Mask := [259512229402444357352478392854987422915,
    260215927645423530883757052741940396995,338953159128644469015403805423079260415,
    340282366920938463463374607431768211455]
  have hc : (data.all fun m => decide (∀ k : Fin 15, axisCodeCount k = 4 * axisAugmentationCount k →
      kernelRowTest m k = true → RankFivePair m k)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hc m hm)) k hsize htest

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem extraspecial_head_le_two_check (k : Fin 15) : axisCodeCount k ≤ 4 * axisAugmentationCount k := by
  revert k
  decide +kernel

end Erdos1162.BinaryHighTop
