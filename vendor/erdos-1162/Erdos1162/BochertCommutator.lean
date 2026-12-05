module

public import Mathlib.GroupTheory.Perm.Support

/-!
# Supports of permutation commutators

For permutations `p` and `q` of a finite set, the points where `pq` and `qp` disagree lie in the
support overlap or its preimages under `p` and `q`
(`perm_disagreement_mem_overlap_union_preimages`), so the commutator `pq(qp)⁻¹` moves at most
`3 |supp p ∩ supp q|` points (`perm_commutator_support_card_le_three_inter`). If `q` moves a point
of the support of `p` outside it, then `p` and `q` do not commute
(`perm_mul_ne_mul_of_maps_support_outside`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The disagreement set of the two product orders is contained in the
support overlap and its two preimages. -/
theorem perm_disagreement_mem_overlap_union_preimages (p q : Perm X) {x : X}
    (h : (p*q) x ≠ (q*p) x) :
    x ∈ (p.support ∩ q.support) ∪
      (p.support ∩ q.support).map p.symm.toEmbedding ∪
      (p.support ∩ q.support).map q.symm.toEmbedding := by
  rw [Perm.mul_apply,Perm.mul_apply] at h
  by_cases hp : x ∈ p.support <;> by_cases hq : x ∈ q.support
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp,hq⟩))
  · have hqx : q x = x := not_ne_iff.mp (mt Perm.mem_support.mpr hq)
    have hqpx : p x ∈ q.support := Perm.mem_support.mpr (by
      rw [hqx] at h
      exact Ne.symm h)
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨p x,
      Finset.mem_inter.mpr ⟨Perm.apply_mem_support.mpr hp,hqpx⟩,p.symm_apply_apply x⟩
  · have hpx : p x = x := not_ne_iff.mp (mt Perm.mem_support.mpr hp)
    have hpqx : q x ∈ p.support := Perm.mem_support.mpr (by rwa [hpx] at h)
    apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨q x,
      Finset.mem_inter.mpr ⟨hpqx,Perm.apply_mem_support.mpr hq⟩,q.symm_apply_apply x⟩
  · have hpx : p x = x := not_ne_iff.mp (mt Perm.mem_support.mpr hp)
    have hqx : q x = x := not_ne_iff.mp (mt Perm.mem_support.mpr hq)
    exact (h (by rw [hpx,hqx,hpx])).elim

/-- The support of a commutator has at most three times the size of the
intersection of the two permutation supports. -/
theorem perm_commutator_support_card_le_three_inter (p q : Perm X) :
    (((p*q)*((q*p)⁻¹)).support).card ≤ 3*(p.support ∩ q.support).card := by
  let C := p.support ∩ q.support
  let S := ((p*q)*((q*p)⁻¹)).support
  let D := S.map (q*p).symm.toEmbedding
  have hsub : D ⊆ C ∪ C.map p.symm.toEmbedding ∪ C.map q.symm.toEmbedding := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    have hy' : ((p*q)*((q*p)⁻¹)) y ≠ y := Perm.mem_support.mp hy
    apply perm_disagreement_mem_overlap_union_preimages
    intro he
    apply hy'
    rw [Perm.mul_apply]
    exact he.trans ((q*p).apply_symm_apply y)
  calc
    S.card = D.card := by simp [D]
    _ ≤ (C ∪ C.map p.symm.toEmbedding ∪ C.map q.symm.toEmbedding).card :=
      Finset.card_le_card hsub
    _ ≤ (C ∪ C.map p.symm.toEmbedding).card + (C.map q.symm.toEmbedding).card :=
      Finset.card_union_le _ _
    _ ≤ C.card + (C.map p.symm.toEmbedding).card + (C.map q.symm.toEmbedding).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = 3*C.card := by simp only [Finset.card_map]; omega

/-- Moving a point of the support outside that support rules out commuting. -/
theorem perm_mul_ne_mul_of_maps_support_outside (p q : Perm X) {x : X}
    (hx : x ∈ p.support) (hqx : q x ∉ p.support) : p*q ≠ q*p := by
  intro h
  have hfix : p (q x) = q x := not_ne_iff.mp (mt Perm.mem_support.mpr hqx)
  have he : p (q x) = q (p x) := congrArg (fun r : Perm X => r x) h
  exact (Perm.mem_support.mp hx) (q.injective (he.symm.trans hfix))

/-- The same support witness gives a nonidentity commutator. -/
theorem perm_commutator_ne_one_of_maps_support_outside (p q : Perm X) {x : X}
    (hx : x ∈ p.support) (hqx : q x ∉ p.support) : (p*q)*((q*p)⁻¹) ≠ 1 :=
  fun h => perm_mul_ne_mul_of_maps_support_outside p q hx hqx (mul_inv_eq_one.mp h)

end Erdos1162

#print axioms Erdos1162.perm_commutator_support_card_le_three_inter
#print axioms Erdos1162.perm_mul_ne_mul_of_maps_support_outside

#print axioms Erdos1162.perm_commutator_ne_one_of_maps_support_outside
