module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Matrix.Notation

/-! One orbit of the alternating group on the affine structures of eight points, labelled by the
nonzero vectors of `𝔽₂⁴`, and two generators of the alternating group acting on the labels by
linear automorphisms. -/

@[expose] public section

open Equiv Pointwise

namespace Erdos1162

/-- The affine structure on the eight points `Fin 8` with label `v`, as its set of fourteen
planes, for a labelling of one orbit of the alternating group by the nonzero vectors of `𝔽₂⁴`;
the label `0` gives the empty set. Three distinct structures of the orbit that share a bisection
have labels with sum zero. These facts (that the entries are affine structures, that they form
one orbit, and the sum rule) were checked by the search script that produced the table; the
proofs here do not use them. -/
def labelledAffineStructure (v : Fin 4 → ZMod 2) : Finset (Finset (Fin 8)) :=
  (List.lookup v [
    (![1, 0, 0, 0], {{0, 1, 2, 3}, {0, 1, 4, 5}, {0, 1, 6, 7}, {0, 2, 4, 6}, {0, 2, 5, 7},
      {0, 3, 4, 7}, {0, 3, 5, 6}, {1, 2, 4, 7}, {1, 2, 5, 6}, {1, 3, 4, 6},
      {1, 3, 5, 7}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}),
    (![0, 1, 0, 0], {{0, 1, 2, 3}, {0, 1, 4, 6}, {0, 1, 5, 7}, {0, 2, 4, 7}, {0, 2, 5, 6},
      {0, 3, 4, 5}, {0, 3, 6, 7}, {1, 2, 4, 5}, {1, 2, 6, 7}, {1, 3, 4, 7},
      {1, 3, 5, 6}, {2, 3, 4, 6}, {2, 3, 5, 7}, {4, 5, 6, 7}}),
    (![1, 1, 0, 0], {{0, 1, 2, 3}, {0, 1, 4, 7}, {0, 1, 5, 6}, {0, 2, 4, 5}, {0, 2, 6, 7},
      {0, 3, 4, 6}, {0, 3, 5, 7}, {1, 2, 4, 6}, {1, 2, 5, 7}, {1, 3, 4, 5},
      {1, 3, 6, 7}, {2, 3, 4, 7}, {2, 3, 5, 6}, {4, 5, 6, 7}}),
    (![0, 0, 1, 0], {{0, 1, 2, 4}, {0, 1, 3, 5}, {0, 1, 6, 7}, {0, 2, 3, 7}, {0, 2, 5, 6},
      {0, 3, 4, 6}, {0, 4, 5, 7}, {1, 2, 3, 6}, {1, 2, 5, 7}, {1, 3, 4, 7},
      {1, 4, 5, 6}, {2, 3, 4, 5}, {2, 4, 6, 7}, {3, 5, 6, 7}}),
    (![1, 0, 1, 0], {{0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 6, 7}, {0, 2, 3, 6}, {0, 2, 4, 7},
      {0, 3, 5, 7}, {0, 4, 5, 6}, {1, 2, 3, 7}, {1, 2, 4, 6}, {1, 3, 5, 6},
      {1, 4, 5, 7}, {2, 3, 4, 5}, {2, 5, 6, 7}, {3, 4, 6, 7}}),
    (![0, 1, 1, 0], {{0, 1, 2, 7}, {0, 1, 3, 6}, {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 5, 6},
      {0, 3, 5, 7}, {0, 4, 6, 7}, {1, 2, 3, 5}, {1, 2, 4, 6}, {1, 3, 4, 7},
      {1, 5, 6, 7}, {2, 3, 6, 7}, {2, 4, 5, 7}, {3, 4, 5, 6}}),
    (![1, 1, 1, 0], {{0, 1, 2, 6}, {0, 1, 3, 7}, {0, 1, 4, 5}, {0, 2, 3, 5}, {0, 2, 4, 7},
      {0, 3, 4, 6}, {0, 5, 6, 7}, {1, 2, 3, 4}, {1, 2, 5, 7}, {1, 3, 5, 6},
      {1, 4, 6, 7}, {2, 3, 6, 7}, {2, 4, 5, 6}, {3, 4, 5, 7}}),
    (![0, 0, 0, 1], {{0, 1, 2, 4}, {0, 1, 3, 6}, {0, 1, 5, 7}, {0, 2, 3, 5}, {0, 2, 6, 7},
      {0, 3, 4, 7}, {0, 4, 5, 6}, {1, 2, 3, 7}, {1, 2, 5, 6}, {1, 3, 4, 5},
      {1, 4, 6, 7}, {2, 3, 4, 6}, {2, 4, 5, 7}, {3, 5, 6, 7}}),
    (![1, 0, 0, 1], {{0, 1, 2, 7}, {0, 1, 3, 5}, {0, 1, 4, 6}, {0, 2, 3, 6}, {0, 2, 4, 5},
      {0, 3, 4, 7}, {0, 5, 6, 7}, {1, 2, 3, 4}, {1, 2, 5, 6}, {1, 3, 6, 7},
      {1, 4, 5, 7}, {2, 3, 5, 7}, {2, 4, 6, 7}, {3, 4, 5, 6}}),
    (![0, 1, 0, 1], {{0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 5, 7}, {0, 2, 3, 7}, {0, 2, 4, 5},
      {0, 3, 5, 6}, {0, 4, 6, 7}, {1, 2, 3, 5}, {1, 2, 4, 7}, {1, 3, 6, 7},
      {1, 4, 5, 6}, {2, 3, 4, 6}, {2, 5, 6, 7}, {3, 4, 5, 7}}),
    (![1, 1, 0, 1], {{0, 1, 2, 5}, {0, 1, 3, 7}, {0, 1, 4, 6}, {0, 2, 3, 4}, {0, 2, 6, 7},
      {0, 3, 5, 6}, {0, 4, 5, 7}, {1, 2, 3, 6}, {1, 2, 4, 7}, {1, 3, 4, 5},
      {1, 5, 6, 7}, {2, 3, 5, 7}, {2, 4, 5, 6}, {3, 4, 6, 7}}),
    (![0, 0, 1, 1], {{0, 1, 2, 4}, {0, 1, 3, 7}, {0, 1, 5, 6}, {0, 2, 3, 6}, {0, 2, 5, 7},
      {0, 3, 4, 5}, {0, 4, 6, 7}, {1, 2, 3, 5}, {1, 2, 6, 7}, {1, 3, 4, 6},
      {1, 4, 5, 7}, {2, 3, 4, 7}, {2, 4, 5, 6}, {3, 5, 6, 7}}),
    (![1, 0, 1, 1], {{0, 1, 2, 6}, {0, 1, 3, 5}, {0, 1, 4, 7}, {0, 2, 3, 4}, {0, 2, 5, 7},
      {0, 3, 6, 7}, {0, 4, 5, 6}, {1, 2, 3, 7}, {1, 2, 4, 5}, {1, 3, 4, 6},
      {1, 5, 6, 7}, {2, 3, 5, 6}, {2, 4, 6, 7}, {3, 4, 5, 7}}),
    (![0, 1, 1, 1], {{0, 1, 2, 5}, {0, 1, 3, 6}, {0, 1, 4, 7}, {0, 2, 3, 7}, {0, 2, 4, 6},
      {0, 3, 4, 5}, {0, 5, 6, 7}, {1, 2, 3, 4}, {1, 2, 6, 7}, {1, 3, 5, 7},
      {1, 4, 5, 6}, {2, 3, 5, 6}, {2, 4, 5, 7}, {3, 4, 6, 7}}),
    (![1, 1, 1, 1], {{0, 1, 2, 7}, {0, 1, 3, 4}, {0, 1, 5, 6}, {0, 2, 3, 5}, {0, 2, 4, 6},
      {0, 3, 6, 7}, {0, 4, 5, 7}, {1, 2, 3, 6}, {1, 2, 4, 5}, {1, 3, 5, 7},
      {1, 4, 6, 7}, {2, 3, 4, 7}, {2, 5, 6, 7}, {3, 4, 5, 6}})
  ]).getD ∅

/-- Distinct labels give distinct affine structures. -/
theorem labelledAffineStructure_injective : Function.Injective labelledAffineStructure := by
  have h : ∀ v w : Fin 4 → ZMod 2,
      labelledAffineStructure v = labelledAffineStructure w → v = w := by
    decide +kernel
  exact fun v w => h v w

/-- The even permutation `swap 0 1 * finRotate 8` carries the labelled affine structures to
labelled affine structures through a linear automorphism of the labels. -/
theorem exists_linearEquiv_swap_mul_finRotate_smul_labelledAffineStructure :
    ∃ L : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2), ∀ v,
      (swap 0 1 * finRotate 8) • labelledAffineStructure v = labelledAffineStructure (L v) := by
  refine ⟨LinearEquiv.ofLinearMap
    (Matrix.toLin' !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 1, 1; 0, 1, 1, 0])
    (Matrix.toLin' !![1, 0, 1, 0; 0, 1, 1, 0; 0, 1, 1, 1; 1, 0, 0, 1]) ?_ ?_, ?_⟩
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
    congr 1
    decide
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
    congr 1
    decide
  · simp only [LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply]
    decide +kernel

/-- The even permutation `finRotate 8 * swap 0 1` carries the labelled affine structures to
labelled affine structures through a linear automorphism of the labels. -/
theorem exists_linearEquiv_finRotate_mul_swap_smul_labelledAffineStructure :
    ∃ L : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2), ∀ v,
      (finRotate 8 * swap 0 1) • labelledAffineStructure v = labelledAffineStructure (L v) := by
  refine ⟨LinearEquiv.ofLinearMap
    (Matrix.toLin' !![1, 1, 0, 0; 0, 1, 1, 1; 0, 1, 1, 0; 1, 0, 0, 1])
    (Matrix.toLin' !![0, 1, 1, 1; 1, 1, 1, 1; 1, 1, 0, 1; 0, 1, 1, 0]) ?_ ?_, ?_⟩
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
    congr 1
    decide
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
    congr 1
    decide
  · simp only [LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply]
    decide +kernel

/-- The permutation `swap 0 1 * finRotate 8` moves some labelled affine structure. -/
theorem exists_swap_mul_finRotate_smul_labelledAffineStructure_ne :
    ∃ v, (swap 0 1 * finRotate 8) • labelledAffineStructure v ≠ labelledAffineStructure v := by
  decide +kernel

end Erdos1162
