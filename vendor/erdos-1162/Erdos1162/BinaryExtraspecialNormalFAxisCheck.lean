module

public import Erdos1162.BinaryExtraspecialModuleAugmentation
public import Erdos1162.BinaryExtraspecialCarryWords

/-!
# Axis exponent checks for the extraspecial top

Defines, for catalogue axes `k` and `a`, the carry-fixed codes, the words acting trivially on `k`
modulo `a` and their central members, and the augmentation codes. `exists_axis_exponents` checks
that for every head-two axis `k` and axis `a` inside it there are exponents `d`, `z` bounding the
derived and central contributions with `4d + 5z ≤ 32` and `z ≤ 4`, and
`eq_zero_or_eq_120_of_mem_center` shows that the only central group words are `0` and `120`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock TreeSylowEight

/-- Codes of the axis `k` whose differences under the four carry generators land in the axis
`a`. -/
def carryFixedCodes (k a : Fin 15) : List (BitVec 8) :=
  List.filter
    (fun c => List.all (List.finRange 4) fun i =>
      inMask (moduleMask a) (actWord (carryGenerator i) c ^^^ c))
    (codedSpan (moduleBasis k))

/-- The word `w` moves every basis code of the axis `k` into the axis `a`. -/
def wordFixesAxisMod (k a : Fin 15) (w : Fin 128) : Bool :=
  List.all (moduleBasis k) fun c => inMask (moduleMask a) (actWord w c ^^^ c)

/-- The group words that act trivially on the axis `k` modulo the axis `a`. -/
def axisTrivialWords (k a : Fin 15) : List (Fin 128) :=
  List.filter (wordFixesAxisMod k a) actionWords

/-- The words among `axisTrivialWords k a` that lie in the center. -/
def axisTrivialCentralWords (k a : Fin 15) : List (Fin 128) :=
  List.filter (fun x => x == 0 || x == 120) (axisTrivialWords k a)

/-- Codes of the axis `a` that lie in the augmentation of the axis `k`. -/
def axisAugmentationCodes (k a : Fin 15) : List (BitVec 8) :=
  List.filter (fun c => inMask (augmentationMask k) c) (codedSpan (moduleBasis a))

/-- The number of codes in the axis `k`. -/
def axisCodeCount (k : Fin 15) : ℕ := List.length (codedSpan (moduleBasis k))

/-- The number of codes in the augmentation of the axis `k`. -/
def axisAugmentationCount (k : Fin 15) : ℕ := List.length (codedSpan (augmentationBasis k))

/-- For each axis `k` with a two-dimensional head and each axis `a` inside it, there are small
exponents `d` and `z` bounding the derived and central contributions. -/
theorem exists_axis_exponents (k a : Fin 15) : axisCodeCount k = 4 * axisAugmentationCount k →
    moduleMask a ||| moduleMask k = moduleMask k →
    ∃ d z : Fin 7,
      2 * axisAugmentationCount k ≤ (axisAugmentationCodes k a).length * 2 ^ d.val ∧
      (carryFixedCodes k a).length * (axisTrivialCentralWords k a).length ≤
        axisCodeCount a * 2 ^ z.val ∧
      4 * d.val + 5 * z.val ≤ 32 ∧ z.val ≤ 4 ∧
      (augmentationMask k ||| moduleMask a = moduleMask a ∨
        ∃ zn : Fin 5,
          (carryFixedCodes k a).length * (axisTrivialWords k a).length ≤
            2 * axisCodeCount a * 2 ^ zn.val ∧
          4 * d.val + 5 * zn.val ≤ 32) := by
  revert k a
  decide +kernel

/-- The coded spans of each axis and of its augmentation have no repeated codes. -/
theorem axis_codedSpan_nodup (k : Fin 15) :
    (codedSpan (moduleBasis k)).Nodup ∧ (codedSpan (augmentationBasis k)).Nodup := by
  revert k
  decide +kernel

/-- Among the group words, only `0` and `120` commute with the four carry generators. -/
private theorem eq_zero_or_eq_120_of_commute_carry (w : Fin 128) :
    blockWordMask.testBit w.val = true →
      ((List.finRange 4).all fun i =>
        product w (carryGenerator i) == product (carryGenerator i) w) = true →
      w = 0 ∨ w = 120 := by
  revert w
  decide +kernel

private theorem carryGenerator_action_mem (i : Fin 4) :
    action (word (carryGenerator i)) ∈ finBlock :=
  mem_finBlock_iff_exists_masked_word.mpr
    ⟨carryGenerator i, (by decide +kernel : ∀ j : Fin 4,
      blockWordMask.testBit (carryGenerator j).val = true) i, rfl⟩

/-- A group word whose element is central in the block group is `0` or `120`. -/
theorem eq_zero_or_eq_120_of_mem_center {w : Fin 128} (hw : w ∈ actionWords)
    (hcen : (⟨action (word w), (mem_actionWords _).mp hw⟩ : finBlock) ∈
      Subgroup.center finBlock) :
    w = 0 ∨ w = 120 := by
  have hbit : blockWordMask.testBit w.val = true := by
    simpa [actionWords] using hw
  refine eq_zero_or_eq_120_of_commute_carry w hbit (List.all_eq_true.mpr fun i _ => ?_)
  have hcomm := Subgroup.mem_center_iff.mp hcen ⟨_, carryGenerator_action_mem i⟩
  have hperm : action (word (carryGenerator i)) * action (word w) =
      action (word w) * action (word (carryGenerator i)) := congrArg Subtype.val hcomm
  rw [← map_mul, ← map_mul, ← word_product, ← word_product] at hperm
  have hprod := congrArg (fun π : Equiv.Perm (Fin 8) => decode ⇑π) hperm
  simp only [decode_word] at hprod
  exact beq_iff_eq.mpr hprod.symm

end Erdos1162.ExtraspecialBinaryModule
