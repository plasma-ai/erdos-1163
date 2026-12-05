module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parity graphs and their standard columns

Fix vectors `s_0, …, s_{m-1} ∈ 𝔽₂⁸`, the pair-sum basis, and a form `φ ∈ 𝔽₂ᵐ`. The parity graph
of `φ` is the subspace
`Γ_φ = {(z | ∑_j μ_j s_j) : μ ∈ 𝔽₂ᵐ, z ∈ 𝔽₂⁸, ∑_i z_i = ∑_j μ_j φ_j}`
of the pair-coordinate space `𝔽₂¹⁶` of stacked vectors `(z | s) = Fin.append z s`: the parity of
the lower block is the linear form with values `φ_j` at the `s_j`. Its standard columns, in this
order, are `(φ_j 1_0 | s_j)` for `j = 0, …, m - 1` and then `(1_0 + 1_i | 0)` for
`i = 7, 6, …, 1`. They span `Γ_φ`, and they are linearly independent when the `s_j` are, so that
`Γ_φ` then has dimension `m + 7`.
-/

@[expose] public section

set_option autoImplicit false

open Module Submodule

namespace Erdos1162

variable {m : ℕ}

/-- Stacking is additive: `(z | s) + (z' | s') = (z + z' | s + s')`. -/
private theorem append_add_append (z z' s s' : Fin 8 → ZMod 2) :
    (Fin.append z s + Fin.append z' s' : Fin 16 → ZMod 2) = Fin.append (z + z') (s + s') := by
  apply (Fin.appendEquiv 8 8).symm.injective
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp only [Fin.appendEquiv, Equiv.symm, Equiv.coe_fn_mk] <;>
    simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

/-- Stacking commutes with scalars: `c (z | s) = (c z | c s)`. -/
private theorem smul_append (c : ZMod 2) (z s : Fin 8 → ZMod 2) :
    (c • Fin.append z s : Fin 16 → ZMod 2) = Fin.append (c • z) (c • s) := by
  apply (Fin.appendEquiv 8 8).symm.injective
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp only [Fin.appendEquiv, Equiv.symm, Equiv.coe_fn_mk] <;>
    simp only [Pi.smul_apply, Fin.append_left, Fin.append_right]

/-- The zero vector is `(0 | 0)`. -/
private theorem append_zero_zero :
    (Fin.append (0 : Fin 8 → ZMod 2) (0 : Fin 8 → ZMod 2) : Fin 16 → ZMod 2) = 0 := by
  apply (Fin.appendEquiv 8 8).symm.injective
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp only [Fin.appendEquiv, Equiv.symm, Equiv.coe_fn_mk] <;>
    simp only [Pi.zero_apply, Fin.append_left, Fin.append_right]

/-- The parity graph `Γ_φ` of the form `φ ∈ 𝔽₂ᵐ` for the pair-sum basis `s`: the vectors
`(z | ∑_j μ_j s_j)` with `μ ∈ 𝔽₂ᵐ`, `z ∈ 𝔽₂⁸` and `∑_i z_i = ∑_j μ_j φ_j`. -/
def parityGraph (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2) :
    Submodule (ZMod 2) (Fin 16 → ZMod 2) where
  carrier := {v | ∃ μ : Fin m → ZMod 2, ∃ z : Fin 8 → ZMod 2,
    ∑ i, z i = ∑ j, μ j * φ j ∧ Fin.append z (∑ j, μ j • s j) = v}
  add_mem' := by
    rintro _ _ ⟨μ, z, hz, rfl⟩ ⟨μ', z', hz', rfl⟩
    refine ⟨μ + μ', z + z', ?_, ?_⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hz, hz']
    · simp only [append_add_append, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  zero_mem' := ⟨0, 0, by simp, by simpa using append_zero_zero⟩
  smul_mem' := by
    rintro c _ ⟨μ, z, hz, rfl⟩
    refine ⟨c • μ, c • z, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz, mul_assoc]
    · simp only [smul_append, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

/-- `v ∈ Γ_φ` exactly when `v = (z | ∑_j μ_j s_j)` for some `μ` and `z` with
`∑_i z_i = ∑_j μ_j φ_j`. -/
theorem mem_parityGraph {s : Fin m → Fin 8 → ZMod 2} {φ : Fin m → ZMod 2}
    {v : Fin 16 → ZMod 2} :
    v ∈ parityGraph s φ ↔ ∃ μ : Fin m → ZMod 2, ∃ z : Fin 8 → ZMod 2,
      ∑ i, z i = ∑ j, μ j * φ j ∧ Fin.append z (∑ j, μ j • s j) = v :=
  Iff.rfl

/-- The standard columns of `Γ_φ`, in this order: column `j < m` is `(φ_j 1_0 | s_j)`, and
column `m + t`, for `t < 7`, is `(1_0 + 1_{7 - t} | 0)`. -/
def parityGraphColumn (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2) :
    Fin (m + 7) → Fin 16 → ZMod 2 :=
  Fin.append (fun j => Fin.append (φ j • Pi.single 0 1 : Fin 8 → ZMod 2) (s j))
    (fun t => Fin.append (Pi.single 0 1 + Pi.single t.rev.succ 1 : Fin 8 → ZMod 2)
      (0 : Fin 8 → ZMod 2))

/-- Column `j < m` of `Γ_φ` is `(φ_j 1_0 | s_j)`. -/
theorem parityGraphColumn_castAdd (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2)
    (j : Fin m) :
    parityGraphColumn s φ (Fin.castAdd 7 j) =
      Fin.append (φ j • Pi.single 0 1 : Fin 8 → ZMod 2) (s j) :=
  Fin.append_left _ _ j

/-- Column `m + t` of `Γ_φ`, for `t < 7`, is `(1_0 + 1_{7 - t} | 0)`. -/
theorem parityGraphColumn_natAdd (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2)
    (t : Fin 7) :
    parityGraphColumn s φ (Fin.natAdd m t) =
      Fin.append (Pi.single 0 1 + Pi.single t.rev.succ 1 : Fin 8 → ZMod 2)
        (0 : Fin 8 → ZMod 2) :=
  Fin.append_right _ _ t

/-- The standard columns lie in `Γ_φ`. -/
theorem parityGraphColumn_mem_parityGraph (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2)
    (b : Fin (m + 7)) : parityGraphColumn s φ b ∈ parityGraph s φ := by
  refine Fin.addCases (fun j => ?_) (fun t => ?_) b
  · rw [parityGraphColumn_castAdd]
    refine ⟨Pi.single j 1, φ j • Pi.single 0 1, ?_, ?_⟩
    · simp [Pi.single_apply]
    · simp [Pi.single_apply, ite_smul]
  · rw [parityGraphColumn_natAdd]
    refine ⟨0, Pi.single 0 1 + Pi.single t.rev.succ 1, ?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      decide
    · simp

/-- The standard columns span `Γ_φ`. -/
theorem span_range_parityGraphColumn (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2) :
    span (ZMod 2) (Set.range (parityGraphColumn s φ)) = parityGraph s φ := by
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨b, rfl⟩
    exact parityGraphColumn_mem_parityGraph s φ b
  rintro _ ⟨μ, z, hz, rfl⟩
  have hcomb : Fin.append z (∑ j, μ j • s j) =
      ∑ j, μ j • parityGraphColumn s φ (Fin.castAdd 7 j) +
        ∑ k : Fin 7, z k.succ • parityGraphColumn s φ (Fin.natAdd m k.rev) := by
    simp only [parityGraphColumn_castAdd, parityGraphColumn_natAdd, Fin.rev_rev]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.append_left]
      rw [Fin.sum_univ_succ] at hz
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Pi.single_eq_same, mul_one, Pi.single_apply,
          fun k : Fin 7 => (Fin.succ_ne_zero k).symm, ite_false, add_zero, ← hz]
        have h2 : ∀ x y : ZMod 2, x = x + y + y := by decide
        exact h2 _ _
      · simp only [Pi.single_apply, Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero,
          zero_add, Fin.succ_inj, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.append_right,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hcomb]
  exact add_mem (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨_, rfl⟩))
    (sum_mem fun k _ => smul_mem _ _ (subset_span ⟨_, rfl⟩))

/-- When the pair-sum basis `s` is linearly independent, so are the standard columns of `Γ_φ`. -/
theorem linearIndependent_parityGraphColumn {s : Fin m → Fin 8 → ZMod 2}
    (hs : LinearIndependent (ZMod 2) s) (φ : Fin m → ZMod 2) :
    LinearIndependent (ZMod 2) (parityGraphColumn s φ) := by
  rw [Fintype.linearIndependent_iff] at hs ⊢
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [parityGraphColumn_castAdd, parityGraphColumn_natAdd] at hg
  have hupper : ∀ j, g (Fin.castAdd 7 j) = 0 := by
    refine hs (fun j => g (Fin.castAdd 7 j)) (funext fun i => ?_)
    have h := congrFun hg (Fin.natAdd 8 i)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.append_right,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have hlower : ∀ t, g (Fin.natAdd m t) = 0 := by
    intro t
    have h := congrFun hg (Fin.castAdd 8 t.rev.succ)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.append_left,
      hupper, Finset.sum_const_zero, zero_add, Pi.zero_apply, Pi.single_apply,
      Fin.succ_ne_zero, ite_false, Fin.succ_inj, Fin.rev_inj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  intro b
  exact Fin.addCases hupper hlower b

/-- When the pair-sum basis `s` is linearly independent, `Γ_φ` has dimension `m + 7`. -/
theorem finrank_parityGraph {s : Fin m → Fin 8 → ZMod 2} (hs : LinearIndependent (ZMod 2) s)
    (φ : Fin m → ZMod 2) : finrank (ZMod 2) (parityGraph s φ) = m + 7 := by
  rw [← span_range_parityGraphColumn,
    finrank_span_eq_card (linearIndependent_parityGraphColumn hs φ), Fintype.card_fin]

end Erdos1162
