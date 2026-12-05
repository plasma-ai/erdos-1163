module

public import Erdos1162.BinaryHighTopKernelData
public import Erdos1162.SectionCoverage

/-!
# Checked quotient envelopes for the rank-five high tops

Defines commutator test words for the retained tops (`actorTests`), a displacement test on a kernel
basis (`trivialOnKernel`), the denominator size of a kernel axis and top image (`denominatorSize`)
and the derived and center bit budgets (`highDerivedBits`, `highCenterBits`). For each rank-five
pair and each small denominator row passing the tests, either the row is the specified exceptional
one or the budgets `d` and `z` satisfy the counting bounds with `d + z ≤ 8` and `z ≤ 4`
(`quotientEnvelopeCheck`).
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162.BinaryHighTop

open TreeSylowEight ExtraspecialBinaryModule

/-- A small collection of commutator tests for each retained literal top. -/
def actorTests (m : Mask) : List (Fin 128) :=
  if m == 260215927645423530883757052741940396995 then [1,6,8] else [1,2,40]

def commutatorWord (g h : Fin 128) : Fin 128 :=
  product (product (product g h) (inverse g)) (inverse h)

theorem commutatorWord_action (g h : Fin 128) :
    elementPermutation ⟨commutatorWord g h⟩ = ⁅elementPermutation ⟨g⟩,elementPermutation ⟨h⟩⁆ := by
  rw [← map_commutatorElement]
  rfl

/-- Test displacements on a fixed basis of the actual kernel. -/
def trivialOnKernel (k a : Fin 15) (g : Fin 128) : Bool :=
  (moduleBasis k).all fun v => inMask (moduleMask a) (actWord g v ^^^ v)

def quotientActorWords (m : Mask) (k a : Fin 15) (j : Mask) : List (Fin 128) :=
  (topWords m).filter fun g => trivialOnKernel k a g &&
    (actorTests m).all fun h => j.getLsbD (commutatorWord g h).val

/-- The exact denominator size is the product of its kernel axis and top image sizes. -/
def denominatorSize (a : Fin 15) (j : Mask) : ℕ := axisCodeCount a * (maskRow j).card

def highDerivedBits (k a : Fin 15) (j : Mask) : ℕ :=
  (2 * axisCodeCount k).log2 - (denominatorSize a j).log2

def highCenterBits (d : ℕ) : ℕ := min 4 (8 - d)

private def highTopCandidates : List Mask :=
  [260215927645423530883757052741940396995,338953159128644469015403805423079260415]

private theorem mem_highTopCandidates {m : Mask} {k : Fin 15} (h : RankFivePair m k) :
    m ∈ highTopCandidates := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel

private theorem actorTests_check (m : Mask) (h : m ∈ highTopCandidates) :
    (actorTests m).all (fun w => m.getLsbD w.val) = true := by
  have hc : (highTopCandidates.all fun m => (actorTests m).all fun w => m.getLsbD w.val) = true := by
    decide +kernel
  exact List.all_eq_true.mp hc m h

theorem actorTest_mem_top {m : Mask} {k : Fin 15} (h : RankFivePair m k)
    {w : Fin 128} (hw : w ∈ actorTests m) : w ∈ topWords m :=
  (mem_topWords m w).mpr (List.all_eq_true.mp (actorTests_check m (mem_highTopCandidates h)) w hw)

private def quotientEnvelope (m : Mask) (k a : Fin 15) (j : Mask) : Prop :=
  RankFivePair m k →
  moduleMask a ||| augmentationMask k = augmentationMask k →
  j ||| derivedMask m = derivedMask m →
  denominatorSize a j < 2 * axisCodeCount k →
  (topWords j).all (trivialOnKernel k a) = true →
  (m = 260215927645423530883757052741940396995 ∧ k = 13 ∧ (a = 0 ∨ a = 1)) ∨
    let d := highDerivedBits k a j
    let z := highCenterBits d
    2 * axisCodeCount k ≤ denominatorSize a j * 2^d ∧
      (carryFixedCodes k a).length * (quotientActorWords m k a j).length ≤ denominatorSize a j * 2^z ∧
      d + z ≤ 8 ∧ z ≤ 4

private instance (m : Mask) (k a : Fin 15) (j : Mask) : Decidable (quotientEnvelope m k a j) := by
  unfold quotientEnvelope
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem quotientEnvelopeCheck (m : Mask) (k a : Fin 15) (j : Mask) (hj : j ∈ fastMasks)
    (hm : RankFivePair m k)
    (hA : moduleMask a ||| augmentationMask k = augmentationMask k)
    (hJ : j ||| derivedMask m = derivedMask m)
    (hcard : denominatorSize a j < 2 * axisCodeCount k)
    (htriv : (topWords j).all (trivialOnKernel k a) = true) :
    (m = 260215927645423530883757052741940396995 ∧ k = 13 ∧ (a = 0 ∨ a = 1)) ∨
      let d := highDerivedBits k a j
      let z := highCenterBits d
      2 * axisCodeCount k ≤ denominatorSize a j * 2^d ∧
        (carryFixedCodes k a).length * (quotientActorWords m k a j).length ≤ denominatorSize a j * 2^z ∧
        d + z ≤ 8 ∧ z ≤ 4 := by
  have hc : (highTopCandidates.all fun m => decide (∀ k a : Fin 15,
      RankFivePair m k → moduleMask a ||| augmentationMask k = augmentationMask k →
      (fastMasks.all fun j => decide (quotientEnvelope m k a j)) = true)) = true := by
    decide +kernel
  have hma := (of_decide_eq_true (List.all_eq_true.mp hc m (mem_highTopCandidates hm))) k a hm hA
  exact (of_decide_eq_true (List.all_eq_true.mp hma j hj) : quotientEnvelope m k a j)
    hm hA hJ hcard htriv

end Erdos1162.BinaryHighTop
