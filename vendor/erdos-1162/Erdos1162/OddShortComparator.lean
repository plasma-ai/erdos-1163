module

public import Erdos1162.OddZeroDefectPredecessorBudget
import Erdos1162.OrbitQuotientCover

/-!
# Odd forward bound from a short comparator

Fix `U ≤ S_w`, a comparator `C ≤ S_v` with `v+2 ≤ w`, and natural numbers `D,d`. If every `J ≤ S_b`
has at most `D·(b+1)^d` times as many quotient maps to `U` as to `C`,
`odd_short_comparator_polynomial` gives every odd polynomial forward bound for subgroups inducing
`U`. The unused label gives a common fixed point in the even predecessor.
-/

public section

open Equiv Filter

namespace Erdos1162

/-- A comparator saving two labels leaves a common fixed point in the even predecessor. -/
theorem odd_short_comparator_polynomial {v w D d : ℕ} (hv : v + 2 ≤ w)
    (U : Subgroup (Perm (Fin w))) (C : Subgroup (Perm (Fin v)))
    (hcomp : ∀ b (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D * (b + 1)^d * Nat.card (OrbitQuotientMap J C)) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let i := Fin.castLEEmb (show v ≤ w - 1 by omega)
  let f := (Perm.viaEmbeddingHom i).comp C.subtype
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp C.subtype_injective
  let x : Fin (w - 1) := ⟨v, by omega⟩
  have hx : x ∉ Set.range i := by
    rintro ⟨y, hy⟩
    have h : y.val = v := congrArg Fin.val hy
    exact (Nat.ne_of_lt y.isLt) h
  have hpre := subgroupFamilyRatio_le_marked_predecessor (D := D) (d := d)
    (show 0 < w by omega) U f.range (fun _ => HasCommonFixedPoint) (by
      rintro n H ⟨u, hu⟩
      refine ⟨u x, fun g hg => ?_⟩
      obtain ⟨l, hl⟩ := hu.1 g hg
      obtain ⟨c, hc⟩ := l.property
      rw [hl x, ← hc]
      exact congrArg u (Perm.viaEmbedding_apply_of_notMem c.val i x hx)) (by
      intro b J
      exact (hcomp b J).trans (Nat.mul_le_mul_left _
        (orbitQuotientMap_card_le_of_surjective J (MonoidHom.ofInjective hf).symm.toMonoidHom
          (MonoidHom.ofInjective hf).symm.surjective)))
  exact odd_forward_row_of_even_predecessor _ _ _ (fun n => familyRatio_nonneg n _)
    (w+d+3) (64*(D:ℝ)) (by positivity) (hpre.mono fun _ h _ => h)
    even_common_fixed_point_polynomial

end Erdos1162

/-- info: 'Erdos1162.odd_short_comparator_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_short_comparator_polynomial
