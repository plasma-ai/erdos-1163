module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projection witnesses for binary orbit quotients

A `ProjectionWitness d` is an orbit together with a nonzero binary linear form on its quotient
`F₂^(d i)`; when every quotient dimension is at most four there are at most sixteen per orbit
(`projectionWitness_card_le`). For surjective orbit projections the pulled-back
`projectionFunctional` is nonzero, and `projection_failure_iff` shows that a subspace fails to map
onto some orbit quotient exactly when it lies in the kernel of one of these functionals.
-/

@[expose] public section

namespace Erdos1162

/-- An orbit and a nonzero binary linear form on its quotient. -/
abbrev ProjectionWitness {ι : Type*} (d : ι → ℕ) :=
  Σ i, {f : Module.Dual (ZMod 2) (Fin (d i) → ZMod 2) // f ≠ 0}

private instance (k : ℕ) : Finite (Module.Dual (ZMod 2) (Fin k → ZMod 2)) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

instance {ι : Type*} [Finite ι] (d : ι → ℕ) : Finite (ProjectionWitness d) := by
  unfold ProjectionWitness
  infer_instance

/-- Each orbit of quotient dimension at most four contributes at most sixteen forms. -/
theorem projectionWitness_card_le {ι : Type*} [Finite ι] (d : ι → ℕ) (hd : ∀ i, d i ≤ 4) :
    Nat.card (ProjectionWitness d) ≤ 16 * Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  unfold ProjectionWitness
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : ι, 16 := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ Nat.card (Module.Dual (ZMod 2) (Fin (d i) → ZMod 2)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = 2 ^ d i := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Subspace.dual_finrank_eq]
          simp
        _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (hd i)
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

variable {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {d : ι → ℕ}

/-- Pull back the orbit's form to the full binary quotient. -/
def projectionFunctional (p : ∀ i, V →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (w : ProjectionWitness d) : Module.Dual (ZMod 2) V :=
  w.2.1.comp (p w.1)

theorem projectionFunctional_ne_zero (p : ∀ i, V →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hsurj : ∀ i, Function.Surjective (p i)) (w : ProjectionWitness d) :
    projectionFunctional p w ≠ 0 := by
  intro h
  apply w.2.2
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj w.1 y
  exact LinearMap.congr_fun h x

/-- A subspace misses an orbit quotient precisely when one of the orbit's
nonzero forms vanishes on that subspace. -/
theorem projection_failure_iff (p : ∀ i, V →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (S : Submodule (ZMod 2) V) :
    (∃ i, S.map (p i) ≠ ⊤) ↔ ∃ w : ProjectionWitness d,
      S ≤ LinearMap.ker (projectionFunctional p w) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hi.lt_top inferInstance
    refine ⟨⟨i, f, hf⟩, LinearMap.le_ker_iff_map.mpr ?_⟩
    simpa [projectionFunctional, Submodule.map_comp] using hmap
  · rintro ⟨⟨i, f, hf⟩, h⟩
    refine ⟨i, fun hi => hf ?_⟩
    have hmap : (S.map (p i)).map f = ⊥ := by
      simpa [projectionFunctional, Submodule.map_comp] using LinearMap.le_ker_iff_map.mp h
    rw [hi] at hmap
    exact LinearMap.ker_eq_top.mp (top_le_iff.mp (LinearMap.le_ker_iff_map.mpr hmap))

end Erdos1162
