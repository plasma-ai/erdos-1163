module

public import Erdos1162.ExtraspecialBlock
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fiber-preserving permutations normalize the extraspecial block

Every permutation of the eight points of the form `(a, c) ↦ (π a, c + t a)`, which permutes the four
pairs by `π` and switches inside the pairs according to `t`, normalizes the extraspecial block
(`mem_normalizer_of_fiber_form`). The proof uses that a binary function on the four points is affine
exactly when its four values sum to zero, and that every bijection of the four points carries
translations to translations.
-/

public section

namespace Erdos1162.ExtraspecialBlock

/-- A binary function on four points is affine exactly when its four values sum to zero. -/
private theorem affine_of_sum_zero :
    ∀ f : Plane → Bit, (∑ x, f x) = 0 →
      ∃ v : Plane, ∃ w : Bit, ∀ x, f x = dot v x + w := by
  decide

private theorem sum_dot_zero : ∀ v : Plane, ∑ x, dot v x = 0 := by
  decide

private theorem two_bit_zero : ∀ b : Bit, b + b = 0 := by decide

private theorem sum_constant_zero : ∀ b : Bit, (∑ _ : Plane, b) = 0 := by decide

/-- Every bijection of the four points carries translations to translations. -/
private theorem map_translation (π : Equiv.Perm Plane) (u : Plane) :
    ∃ u' : Plane, ∀ x : Plane, π (x + u) = π x + u' := by
  have hx : (∑ x : Plane, (π x).1) = 0 := (Equiv.sum_comp π Prod.fst).trans (by decide)
  have hy : (∑ x : Plane, (π x).2) = 0 := (Equiv.sum_comp π Prod.snd).trans (by decide)
  obtain ⟨a, w, ha⟩ := affine_of_sum_zero _ hx
  obtain ⟨b, z, hb⟩ := affine_of_sum_zero _ hy
  refine ⟨(dot a u, dot b u), fun x => Prod.ext ?_ ?_⟩
  · change (π (x + u)).1 = (π x).1 + dot a u
    rw [ha, ha]
    simp [dot]
    ring
  · change (π (x + u)).2 = (π x).2 + dot b u
    rw [hb, hb]
    simp [dot]
    ring

/-- Every permutation of the four pairs and every choice of switches inside the
pairs normalizes the extraspecial action. -/
theorem mem_normalizer_of_fiber_form (π : Equiv.Perm Plane) (t : Plane → Bit)
    (σ : Equiv.Perm Point) (hσ : ∀ p, σ p = (π p.1, p.2 + t p.1)) :
    σ ∈ Subgroup.normalizer block := by
  apply Subgroup.mem_normalizer_fintype
  intro g hg
  obtain ⟨q, w, rfl⟩ := mem_block_iff.mp hg
  obtain ⟨u', hu'⟩ := map_translation π q.1
  let F (x : Plane) := t (x + q.1) + t x + dot q.2 x + w
  have hsum : (∑ x, F x) = 0 := by
    simp only [F, Finset.sum_add_distrib, sum_dot_zero, sum_constant_zero, add_zero]
    change (∑ x, t (Equiv.addRight q.1 x)) + (∑ x, t x) = 0
    rw [Equiv.sum_comp (Equiv.addRight q.1) t, two_bit_zero]
  obtain ⟨v', w', hF⟩ := affine_of_sum_zero (fun y => F (π.symm y))
    ((π.symm.sum_comp F).trans hsum)
  apply mem_block_iff.mpr
  refine ⟨(u', v'), w', ?_⟩
  apply Equiv.ext
  intro p
  obtain ⟨⟨x, z⟩, rfl⟩ := σ.surjective p
  rw [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, σ.symm_apply_apply, Equiv.Perm.mul_apply,
    hσ, hσ]
  simp only [perm_apply, Prod.mk.injEq]
  refine ⟨(hu' x).symm, ?_⟩
  have hx : t (x + q.1) + t x + dot q.2 x + w = dot v' (π x) + w' := by
    simpa only [π.symm_apply_apply, F] using hF (π x)
  change z + t x + dot v' (π x) + w' = z + dot q.2 x + w + t (x + q.1)
  calc
    _ = z + t x + (dot v' (π x) + w') := by abel
    _ = _ := by
      rw [← hx]
      linear_combination two_bit_zero (t x)

end Erdos1162.ExtraspecialBlock
