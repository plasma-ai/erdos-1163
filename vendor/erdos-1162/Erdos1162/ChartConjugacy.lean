module

import Erdos1162.NormalizerMap
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.End

/-!
# Conjugacy of intersecting orbit charts

`IsOrbitChart H P f` says that a chart `f` identifies a local permutation group `P` with the full
restriction of `H` to its image. Two intersecting charts for transitive local groups differ by a
bijection conjugating one group onto the other (`IsOrbitChart.exists_equiv`), and two intersecting
charts for the same transitive group differ by an element of its normalizer
(`IsOrbitChart.exists_normalizer`).
-/

@[expose] public section

namespace Erdos1162

/-- A block chart identifies the given local permutation group with the full
restriction of the global subgroup to the image of the chart. -/
structure IsOrbitChart {Ω X : Type*} (H : Subgroup (Equiv.Perm Ω))
    (P : Subgroup (Equiv.Perm X)) (f : X → Ω) : Prop where
  injective : Function.Injective f
  restrict : ∀ g : H, ∃ h : P, ∀ x, g.1 (f x) = f (h.1 x)
  lift : ∀ h : P, ∃ g : H, ∀ x, g.1 (f x) = f (h.1 x)

namespace IsOrbitChart

variable {Ω X Y : Type*} {H : Subgroup (Equiv.Perm Ω)}
  {P : Subgroup (Equiv.Perm X)} {Q : Subgroup (Equiv.Perm Y)} {f : X → Ω} {k : Y → Ω}

private theorem exists_point (hf : IsOrbitChart H P f) (hk : IsOrbitChart H Q k)
    (hp : ∀ x y, ∃ p : P, p.1 x = y) (hmeet : ∃ x y, f x = k y) (x : X) :
    ∃ y, f x = k y := by
  obtain ⟨x₀, y₀, he⟩ := hmeet
  obtain ⟨p, hp₀⟩ := hp x₀ x
  obtain ⟨g, hg⟩ := hf.lift p
  obtain ⟨q, hq⟩ := hk.restrict g
  exact ⟨q.1 y₀, by rw [← hp₀, ← hg, he, hq]⟩

/-- Intersecting charts for transitive local groups differ by a bijection
which conjugates their two permutation groups. -/
theorem exists_equiv (hf : IsOrbitChart H P f) (hk : IsOrbitChart H Q k)
    (hp : ∀ x y, ∃ p : P, p.1 x = y) (hq : ∀ x y, ∃ q : Q, q.1 x = y)
    (hmeet : ∃ x y, f x = k y) :
    ∃ e : X ≃ Y, (∀ x, f x = k (e x)) ∧ P.map e.permCongrHom.toMonoidHom = Q := by
  choose F hF using hf.exists_point hk hp hmeet
  have hreverse : ∃ y x, k y = f x := by
    obtain ⟨x, y, h⟩ := hmeet
    exact ⟨y, x, h.symm⟩
  have hbij : Function.Bijective F := by
    constructor
    · intro x y h
      exact hf.injective ((hF x).trans ((congrArg k h).trans (hF y).symm))
    · intro y
      obtain ⟨x, hx⟩ := hk.exists_point hf hq hreverse y
      exact ⟨x, hk.injective ((hF x).symm.trans hx.symm)⟩
  let e := Equiv.ofBijective F hbij
  have he (x : X) : f x = k (e x) := hF x
  refine ⟨e, he, ?_⟩
  have hconj (g : H) (p : P) (q : Q)
      (h₁ : ∀ x, g.1 (f x) = f (p.1 x)) (h₂ : ∀ y, g.1 (k y) = k (q.1 y)) :
      e.permCongrHom p.1 = q.1 := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e (p.1 (e.symm (e x))) = q.1 (e x)
    rw [e.symm_apply_apply]
    apply hk.injective
    rw [← he, ← h₁, he x, h₂]
  ext σ
  constructor
  · rintro ⟨p, hp', rfl⟩
    obtain ⟨g, hg⟩ := hf.lift ⟨p, hp'⟩
    obtain ⟨q, hq'⟩ := hk.restrict g
    change e.permCongrHom p ∈ Q
    rw [hconj g ⟨p, hp'⟩ q hg hq']
    exact q.2
  · intro hσ
    obtain ⟨g, hg⟩ := hk.lift ⟨σ, hσ⟩
    obtain ⟨p, hp'⟩ := hf.restrict g
    exact ⟨p.1, p.2, hconj g p ⟨σ, hσ⟩ hp' hg⟩

/-- Charts of the same orbit type that share a point differ by an element
of the normalizer of the local group. -/
theorem exists_normalizer {k : X → Ω} (hf : IsOrbitChart H P f) (hk : IsOrbitChart H P k)
    (hp : ∀ x y, ∃ p : P, p.1 x = y) (hmeet : ∃ x y, f x = k y) :
    ∃ e : Subgroup.normalizer (P : Set (Equiv.Perm X)), ∀ x, f x = k (e.1 x) := by
  obtain ⟨e, he, hP⟩ := hf.exists_equiv hk hp hp hmeet
  refine ⟨⟨e, (mem_normalizer_iff_map_conj _ _).mpr ?_⟩, he⟩
  have hhom : (MulAut.conj e).toMonoidHom = e.permCongrHom.toMonoidHom := by
    ext p x
    rfl
  change P.map (MulAut.conj e).toMonoidHom = P
  rwa [hhom]

end IsOrbitChart

end Erdos1162
