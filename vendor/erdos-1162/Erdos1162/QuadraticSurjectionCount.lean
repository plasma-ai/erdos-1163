module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Surjections with a prescribed quadratic pullback

Pulling back a quadratic form with nondegenerate polar form along a surjection gives a polar form
whose kernel is the kernel of the map (`ker_eq_pullback_polar_ker`). Hence, for such a form `q` on
`F₂^d` and any form `r` on `F₂^k`, at most `2^(d²)` surjective linear maps `f` satisfy `q ∘ f = r`
(`card_surjective_linear_quadratic_pullback_le`), each being determined by an endomorphism of
`F₂^d`.
-/

public section

namespace Erdos1162

/-- Pulling back a quadratic form with nondegenerate polar form along a
surjective map gives a polar form whose kernel is the kernel of that map. -/
theorem ker_eq_pullback_polar_ker {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (q : QuadraticForm K W) (hq : q.polarBilin.Nondegenerate)
    (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    LinearMap.ker f = LinearMap.ker (q.comp f).polarBilin := by
  apply Submodule.ext
  intro x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    apply LinearMap.ext
    intro y
    simp [QuadraticMap.polarBilin_comp, LinearMap.compl₁₂_apply, hx]
  · intro hx
    apply hq.1 (f x)
    intro z
    obtain ⟨y, rfl⟩ := hf z
    have hy := DFunLike.congr_fun hx y
    simpa only [QuadraticMap.polarBilin_comp, LinearMap.compl₁₂_apply,
      LinearMap.zero_apply] using hy

/-- For a fixed quadratic pullback, a surjective map to a binary space with
nondegenerate polar form is determined by an endomorphism of that space. -/
theorem card_surjective_linear_quadratic_pullback_le (k d : ℕ)
    (q : QuadraticForm (ZMod 2) (Fin d → ZMod 2))
    (hq : q.polarBilin.Nondegenerate)
    (r : QuadraticForm (ZMod 2) (Fin k → ZMod 2)) :
    Nat.card {f : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
      Function.Surjective f ∧ q.comp f = r} ≤ 2 ^ (d * d) := by
  classical
  let F := {f : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
    Function.Surjective f ∧ q.comp f = r}
  change Nat.card F ≤ _
  by_cases h : Nonempty F
  · let f₀ := Classical.choice h
    have hker (f : F) : LinearMap.ker f.val = LinearMap.ker r.polarBilin := by
      rw [ker_eq_pullback_polar_ker q hq f.val f.property.1, f.property.2]
    let encode (f : F) :
        {g : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
          LinearMap.ker f₀.val ≤ LinearMap.ker g} :=
      ⟨f.val, le_of_eq ((hker f₀).trans (hker f).symm)⟩
    let lift :
        {g : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
          LinearMap.ker f₀.val ≤ LinearMap.ker g} ≃
        ((Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) :=
      f₀.val.liftOfSurjective f₀.property.1
    have hinj : Function.Injective (fun f : F => lift (encode f)) := by
      intro f g hfg
      exact Subtype.ext (congrArg (fun H => H.val) (lift.injective hfg))
    let mat : ((Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) ≃ₗ[ZMod 2]
        Matrix (Fin d) (Fin d) (ZMod 2) := LinearMap.toMatrix'
    calc
      Nat.card F ≤ Nat.card (Matrix (Fin d) (Fin d) (ZMod 2)) :=
        Nat.card_le_card_of_injective (fun f : F => mat (lift (encode f)))
          (mat.injective.comp hinj)
      _ = 2 ^ (d * d) := by
        change Nat.card (Fin d → Fin d → ZMod 2) = _
        rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul]
  · let : IsEmpty F := ⟨fun f => h ⟨f⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

end Erdos1162
