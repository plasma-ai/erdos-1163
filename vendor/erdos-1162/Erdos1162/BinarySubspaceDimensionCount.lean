module

public import Erdos1162.SubspaceCount
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.SetLike.Fintype

/-!
# Counting binary subspaces by dimension

`natCard_finrank_eq_binaryRankCount` shows that the number of `l`-dimensional subspaces of `𝔽₂^ι` is
`binaryRankCount |ι| l`. The remaining theorems sort a sum over the subspaces of `𝔽₂^R` by
dimension, `∑_{U, P U} g(dim U) = ∑_{k ≤ R} |{U : dim U = k, P U}| g(k)`
(`sum_filter_finrank_eq_sum_range`), with the conditional form `sum_ite_finrank_eq_sum_range` and
its version `sum_ite_finrank_eq_sum_range_of_finrank_le` for any binary space whose subspaces have
dimension at most `n`.
-/

@[expose] public section

namespace Erdos1162

open Module

/-- For a finite set `ι`, the number of `l`-dimensional subspaces of `𝔽₂^ι` is
`[|ι| l]₂`, the number of `l`-dimensional subspaces of `𝔽₂^|ι|`. -/
theorem natCard_finrank_eq_binaryRankCount {ι : Type*} [Fintype ι] (l : ℕ) :
    Nat.card {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = l} =
      binaryRankCount (Fintype.card ι) l := by
  let e : (ι → ZMod 2) ≃ₗ[ZMod 2] (Fin (Fintype.card ι) → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFin ι).symm
  exact Nat.card_congr ((Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun B =>
    Iff.of_eq (congrArg (· = l) (e.finrank_map_eq B).symm))

/-- A sum over the subspaces of a binary space whose dimensions are at most `n`, of a
function of the dimension on the subspaces with a property `P` and zero elsewhere, sorted by
dimension: the `k`-th term counts the `k`-dimensional subspaces with `P`. -/
theorem sum_ite_finrank_eq_sum_range_of_finrank_le {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype (Submodule (ZMod 2) V)] {n : ℕ}
    (hn : ∀ U : Submodule (ZMod 2) V, finrank (ZMod 2) U ≤ n)
    (P : Submodule (ZMod 2) V → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    ∑ U : Submodule (ZMod 2) V, (if P U then g (finrank (ZMod 2) U) else 0) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.card {U : Submodule (ZMod 2) V // finrank (ZMod 2) U = k ∧ P U} : ℝ) * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun U : Submodule (ZMod 2) V => finrank (ZMod 2) U)
    (fun U _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hn U)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.filter_filter,
    ← nsmul_eq_mul, ← Finset.sum_const]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U hU
  rw [(Finset.mem_filter.mp hU).2]

/-- Sorting a sum over the subspaces of `𝔽₂^R` by dimension, in conditional form:
`∑_U [P U] g(dim U) = ∑_{k=0}^{R} |{U : dim U = k, P U}| g(k)`. -/
theorem sum_ite_finrank_eq_sum_range {R : ℕ} [Fintype (Submodule (ZMod 2) (Fin R → ZMod 2))]
    (P : Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2), (if P U then g (finrank (ZMod 2) U) else 0) =
      ∑ k ∈ Finset.range (R + 1),
        (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
          finrank (ZMod 2) U = k ∧ P U} : ℝ) * g k :=
  sum_ite_finrank_eq_sum_range_of_finrank_le
    (fun U => (Submodule.finrank_le U).trans (finrank_fin_fun (ZMod 2)).le) P g

/-- Sorting a sum over the subspaces of `𝔽₂^R` with a property `P` by dimension:
`∑_{U, P U} g(dim U) = ∑_{k=0}^{R} |{U : dim U = k, P U}| g(k)`. -/
theorem sum_filter_finrank_eq_sum_range {R : ℕ}
    [Fintype (Submodule (ZMod 2) (Fin R → ZMod 2))]
    (P : Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2) with P U, g (finrank (ZMod 2) U) =
      ∑ k ∈ Finset.range (R + 1),
        (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
          finrank (ZMod 2) U = k ∧ P U} : ℝ) * g k := by
  rw [Finset.sum_filter]
  exact sum_ite_finrank_eq_sum_range P g

end Erdos1162
