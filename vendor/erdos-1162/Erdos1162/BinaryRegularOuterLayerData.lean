module

public import Erdos1162.ElementaryEightAugmentation
public import Erdos1162.ElementaryEightModuleSeeds
import Mathlib.Tactic.FinCases

/-!
# Certificate data for the regular outer layers

Lists, for the 47 regular module rows `regularRows` on eight coordinates, independent displacement
words (`augBasis`) and 131 layer plans with independent denominator words, all checked by kernel
evaluation. `compatible_covered` gives a plan for every compatible pair of rows, and
`critical_checked` shows that only the critical pairs `(1, 45)` and `(27, 46)` leave room for width
four. `constant_row`, `parity_row` and `full_row` identify rows 1, 45 and 46 as the constants, the
parity-zero words and all words.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 100000000

namespace Erdos1162.BinaryRegularOuterLayers

open ElementaryEightModule
open scoped BigOperators

def basisWords (i : Fin 47) : List Word := (regularRows i).basis.map Prod.fst

/-- Literal products of the displayed K46 and sum-layer bases. -/
def productWords (i : Fin 47) : List Word :=
  (basisWords 27).flatMap fun k => (basisWords i).map (k &&& ·)

/-- Displacement words of basis vectors along three regular translations. -/
def augmentationWords (i : Fin 47) : List Word :=
  ([1, 2, 4] : List (BitVec 3)).flatMap fun g => (basisWords i).map fun b => shift g b ^^^ b

def Compatible (i j : Fin 47) : Prop :=
  ((productWords i).all (maskHas (regularRows j).mask)) = true

def Critical (i j : Fin 47) : Prop :=
  (i = 1 ∧ j = 45) ∨ (i = 27 ∧ j = 46)

instance (i j : Fin 47) : Decidable (Compatible i j) := by unfold Compatible; infer_instance
instance (i j : Fin 47) : Decidable (Critical i j) := by unfold Critical; infer_instance

/-- Independent displacement words in every regular module state. -/
def augBasis (i : Fin 47) : List Word :=
  (#[
  [],
  [],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [51, 204, 85],
  [51, 204, 90],
  [60, 195, 85],
  [60, 195, 90],
  [60, 195, 90],
  [60, 195, 85],
  [51, 204, 90],
  [51, 204, 85],
  [15, 240, 85],
  [15, 240, 102],
  [255, 15, 51],
  [255],
  [15, 240, 102],
  [15, 240, 85],
  [15, 240, 51],
  [60, 195, 90],
  [60, 195, 85],
  [51, 204, 90],
  [51, 204, 85],
  [15, 240, 102],
  [15, 240, 85],
  [255, 15, 51],
  [15, 51, 204, 90],
  [15, 51, 204, 85],
  [15, 51, 204, 90],
  [15, 51, 204, 85],
  [60, 195, 15, 85],
  [51, 204, 15, 85],
  [15, 240, 51, 85],
  [15, 51, 204, 85],
  [3, 12, 48, 192, 5, 80, 17]
  ] : Array (List Word))[i.val]'(by exact i.isLt)

structure LayerPlan where
  source : Fin 47
  target : Fin 47
  denominator : List Word

/-- Independent displacement or product words sufficient to exclude width
four outside the two critical pairs. -/
def plans (i : Fin 131) : LayerPlan :=
  (#[
  ⟨0, 0, []⟩,
  ⟨0, 1, []⟩,
  ⟨0, 2, []⟩,
  ⟨0, 3, []⟩,
  ⟨0, 4, []⟩,
  ⟨0, 5, []⟩,
  ⟨0, 6, []⟩,
  ⟨0, 7, []⟩,
  ⟨0, 8, []⟩,
  ⟨0, 9, []⟩,
  ⟨0, 10, []⟩,
  ⟨0, 11, []⟩,
  ⟨0, 12, []⟩,
  ⟨0, 13, []⟩,
  ⟨0, 14, []⟩,
  ⟨0, 15, []⟩,
  ⟨0, 16, [51]⟩,
  ⟨0, 17, [51]⟩,
  ⟨0, 18, [60]⟩,
  ⟨0, 19, [60]⟩,
  ⟨0, 20, [60]⟩,
  ⟨0, 21, [60]⟩,
  ⟨0, 22, [51]⟩,
  ⟨0, 23, [51]⟩,
  ⟨0, 24, [15]⟩,
  ⟨0, 25, [15]⟩,
  ⟨0, 26, [255]⟩,
  ⟨0, 27, [255]⟩,
  ⟨0, 28, [15]⟩,
  ⟨0, 29, [15]⟩,
  ⟨0, 30, [15]⟩,
  ⟨0, 31, [60, 195]⟩,
  ⟨0, 32, [60, 195]⟩,
  ⟨0, 33, [51, 204]⟩,
  ⟨0, 34, [51, 204]⟩,
  ⟨0, 35, [15, 240]⟩,
  ⟨0, 36, [15, 240]⟩,
  ⟨0, 37, [255, 15]⟩,
  ⟨0, 38, [15, 51, 204]⟩,
  ⟨0, 39, [15, 51, 204]⟩,
  ⟨0, 40, [15, 51, 204]⟩,
  ⟨0, 41, [15, 51, 204]⟩,
  ⟨0, 42, [60, 195, 15]⟩,
  ⟨0, 43, [51, 204, 15]⟩,
  ⟨0, 44, [15, 240, 51]⟩,
  ⟨0, 45, [15, 51, 204, 85]⟩,
  ⟨0, 46, [3, 12, 48, 192, 5]⟩,
  ⟨1, 27, [255, 15]⟩,
  ⟨1, 31, [60, 195, 90]⟩,
  ⟨1, 32, [60, 195, 85]⟩,
  ⟨1, 33, [51, 204, 90]⟩,
  ⟨1, 34, [51, 204, 85]⟩,
  ⟨1, 35, [15, 240, 102]⟩,
  ⟨1, 36, [15, 240, 85]⟩,
  ⟨1, 37, [255, 15, 51]⟩,
  ⟨1, 38, [15, 51, 204, 90]⟩,
  ⟨1, 39, [15, 51, 204, 85]⟩,
  ⟨1, 40, [15, 51, 204, 90]⟩,
  ⟨1, 41, [15, 51, 204, 85]⟩,
  ⟨1, 42, [60, 195, 15, 85]⟩,
  ⟨1, 43, [51, 204, 15, 85]⟩,
  ⟨1, 44, [15, 240, 51, 85]⟩,
  ⟨1, 45, []⟩,
  ⟨1, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨2, 38, [15, 51, 204, 90]⟩,
  ⟨2, 45, [15, 51, 204, 85, 9]⟩,
  ⟨2, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨3, 39, [15, 51, 204, 85]⟩,
  ⟨3, 45, [15, 51, 204, 85, 6]⟩,
  ⟨3, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨4, 40, [15, 51, 204, 90]⟩,
  ⟨4, 45, [15, 51, 204, 85, 10]⟩,
  ⟨4, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨5, 41, [15, 51, 204, 85]⟩,
  ⟨5, 45, [15, 51, 204, 85, 5]⟩,
  ⟨5, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨6, 42, [60, 195, 15, 85]⟩,
  ⟨6, 45, [15, 51, 204, 85, 12]⟩,
  ⟨6, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨7, 43, [51, 204, 15, 85]⟩,
  ⟨7, 45, [15, 51, 204, 85, 3]⟩,
  ⟨7, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨8, 44, [15, 240, 51, 85]⟩,
  ⟨8, 45, [15, 51, 204, 85, 3]⟩,
  ⟨8, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨9, 45, [15, 51, 204, 85, 12, 10]⟩,
  ⟨9, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨10, 45, [15, 51, 204, 85, 12, 5]⟩,
  ⟨10, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨11, 45, [15, 51, 204, 85, 3, 10]⟩,
  ⟨11, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨12, 45, [15, 51, 204, 85, 3, 5]⟩,
  ⟨12, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨13, 45, [15, 51, 204, 85, 6, 3]⟩,
  ⟨13, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨14, 45, [15, 51, 204, 85, 5, 3]⟩,
  ⟨14, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨15, 45, [15, 51, 204, 85, 3, 5]⟩,
  ⟨15, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨16, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨17, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨18, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨19, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨20, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨21, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨22, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨23, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨24, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨25, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨26, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨27, 45, [15, 51, 204, 85, 3, 5, 17]⟩,
  ⟨27, 46, []⟩,
  ⟨28, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨29, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨30, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨31, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨32, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨33, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨34, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨35, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨36, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨37, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨38, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨39, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨40, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨41, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨42, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨43, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨44, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨45, 46, [3, 12, 48, 192, 5, 80, 17, 1]⟩,
  ⟨46, 46, [3, 12, 48, 192, 5, 80]⟩
  ] : Array (LayerPlan))[i.val]'(by exact i.isLt)

theorem augmentation_checked : ∀ i : Fin 47,
    (augBasis i).all (fun w => decide (w ∈ augmentationWords i)) = true ∧ (xorSums (augBasis i)).Nodup := by
  decide +kernel

theorem denominators_checked : ∀ p : Fin 131,
    let r := plans p
    r.denominator.all (fun w => decide (w ∈ augmentationWords r.target ++ productWords r.source)) = true ∧
      (xorSums r.denominator).Nodup := by
  decide +kernel

private def planCandidates (i : Fin 47) : List (Fin 131) :=
  (#[
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
  [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
  [64, 65, 66],
  [67, 68, 69],
  [70, 71, 72],
  [73, 74, 75],
  [76, 77, 78],
  [79, 80, 81],
  [82, 83, 84],
  [85, 86],
  [87, 88],
  [89, 90],
  [91, 92],
  [93, 94],
  [95, 96],
  [97, 98],
  [99],
  [100],
  [101],
  [102],
  [103],
  [104],
  [105],
  [106],
  [107],
  [108],
  [109],
  [110, 111],
  [112],
  [113],
  [114],
  [115],
  [116],
  [117],
  [118],
  [119],
  [120],
  [121],
  [122],
  [123],
  [124],
  [125],
  [126],
  [127],
  [128],
  [129],
  [130]
  ] : Array (List (Fin 131)))[i.val]'(by exact i.isLt)

private def candidate (i j : Fin 47) : Option (Fin 131) :=
  (planCandidates i).find? fun p => (plans p).target == j

private def candidateOK (i j : Fin 47) : Bool :=
  match candidate i j with
  | none => false
  | some p => decide ((plans p).source = i ∧ (plans p).target = j)

private theorem candidate_checked : ∀ i j : Fin 47, Compatible i j → candidateOK i j = true := by
  intro i
  fin_cases i <;> decide +kernel

theorem compatible_covered : ∀ i j : Fin 47, Compatible i j →
    ∃ p : Fin 131, (plans p).source = i ∧ (plans p).target = j := by
  intro i j h
  have h' := candidate_checked i j h
  cases he : candidate i j with
  | none => simp [candidateOK, he] at h'
  | some p => exact ⟨p, by simpa only [candidateOK, he, decide_eq_true_eq] using h'⟩

theorem critical_checked : ∀ p : Fin 131,
    let r := plans p
    (augBasis r.source).length + r.denominator.length + 4 ≤
      (basisWords r.source).length + (basisWords r.target).length → Critical r.source r.target := by
  decide +kernel

theorem basis_in_row : ∀ i : Fin 47, (basisWords i).all (maskHas (regularRows i).mask) = true := by
  decide +kernel

theorem card_row : ∀ i : Fin 47,
    (maskFinset (regularRows i).mask).card = 2^(basisWords i).length := by
  intro i
  fin_cases i <;> decide +kernel

theorem constant_row : ∀ w : Word, maskHas (regularRows 1).mask w ↔ w = 0 ∨ w = 255 := by
  decide +kernel

/-- The ordinary bit numbering of the eight XOR coordinates. -/
def naturalXorLabel : Fin 8 ≃ BitVec 3 where
  toFun i := ⟨i⟩
  invFun i := i.toFin
  left_inv _ := rfl
  right_inv := by intro i; cases i; rfl

theorem parity_row : ∀ w : Word, maskHas (regularRows 45).mask w ↔
    (∑ i : Fin 8, decode w (naturalXorLabel i)) = 0 := by
  decide +kernel

theorem full_row : ∀ w : Word, maskHas (regularRows 46).mask w := by decide +kernel

end Erdos1162.BinaryRegularOuterLayers
