module

public import Erdos1162.NineDiagonalRetainedCount
import Erdos1162.ComparedOrbitDeletion
import Erdos1162.QuotientMapComparison

/-!
# Quotient map comparison for diagonal signed nine-point actions

For a transitive `U ≤ S₉` with a three-point minimal block in the nontrivial diagonal signed case
(block-fixing elements have equal signs on all blocks, and one such element has nontrivial sign),
`nine_diagonal_quotient_maps_le` finds `V₃ ≤ S₃`, `V₅ ≤ S₅` and `D` bounding the quotient maps from
any `J ≤ S_b` to `U` by `D(3^⌊b/3⌋·m₃ + m₅)`, where `m₃` and `m₅` count the quotient maps to `V₃`
and `V₅`.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

/-- The nontrivial diagonal signed case uses the original three-point block
top for retained translations and its faithful five-label signed quotient
for all remaining axes. -/
theorem nine_diagonal_quotient_maps_le (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
    {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)
    (hdiag : ∀ r : U ⧸ nineTripleTranslationKernel U hB hsize,
      (tripleBlockSignWreath U hB hsize r).right = 1 →
        ∀ i j : blockSystem U B, (tripleBlockSignWreath U hB hsize r).left i =
          (tripleBlockSignWreath U hB hsize r).left j)
    (hreflection : ∃ r : U ⧸ nineTripleTranslationKernel U hB hsize,
      (tripleBlockSignWreath U hB hsize r).right = 1 ∧
        ∃ i : blockSystem U B, (tripleBlockSignWreath U hB hsize r).left i ≠ 1) :
    ∃ (V3 : Subgroup (Perm (Fin 3))) (V5 : Subgroup (Perm (Fin 5))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        Nat.card (OrbitQuotientMap J U) ≤
          D*(3^(b/3)*Nat.card (OrbitQuotientMap J V3)+Nat.card (OrbitQuotientMap J V5)) := by
  classical
  let E := nineTripleTranslationKernel U hB hsize
  let T := inducedGroup U (blockSystem U B)
  have hs : Nat.card (blockSystem U B) = 3 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  let e := Finite.equivFinOfCardEq hs
  let f3 := e.permCongrHom.toMonoidHom.comp T.subtype
  have hf3 : Function.Injective f3 := e.permCongrHom.injective.comp Subtype.val_injective
  obtain ⟨f5,hf5⟩ := nine_diagonal_signed_has_five_label_action U hB hsize hdiag
  let Axes := {N : Subgroup U // N.Normal}
  let : Fintype Axes := Fintype.ofFinite _
  let coeff (N : Axes) : ℕ := letI := N.property
    Nat.card ((U ⧸ N.val) ≃* (U ⧸ N.val)) + 1
  refine ⟨f3.range,f5.range,∑ N : Axes, coeff N,fun b J => ?_⟩
  let L := 3^(b/3)*Nat.card (OrbitQuotientMap J f3.range)
  let H := Nat.card (OrbitQuotientMap J f5.range)
  have haxis (N : Axes) : letI := N.property
      Nat.card ({f : J →* U ⧸ N.val // Function.Surjective f}) ≤ coeff N*(L+H) := by
    let := N.property
    by_cases hn : E ≤ N.val
    · let f : U ⧸ E →* U ⧸ N.val := QuotientGroup.lift E (QuotientGroup.mk' N.val)
        (by rwa [QuotientGroup.ker_mk'])
      have hf : Function.Surjective f := by
        intro a
        obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N.val a
        exact ⟨QuotientGroup.mk' E u,rfl⟩
      have h := card_surjective_le_card_orbitQuotientMap (π := f) hf J
      rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf5)] at h
      have hc : 0 < coeff N := Nat.succ_pos _
      exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hc))
    · have h := nine_diagonal_retained_epimorphisms_le U hB hsize hdiag hreflection N.val hn J
      rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf3)] at h
      have h' : Nat.card ({f : J →* U ⧸ N.val // Function.Surjective f}) ≤ Nat.card ((U ⧸ N.val) ≃* (U ⧸ N.val))*L := by
        apply h.trans_eq
        dsimp [L]
        ac_rfl
      have hc : Nat.card ((U ⧸ N.val) ≃* (U ⧸ N.val)) ≤ coeff N := Nat.le_add_right _ _
      exact h'.trans (Nat.mul_le_mul hc (Nat.le_add_right _ _))
  let (N : Axes) : Finite (letI := N.property
      {f : J →* U ⧸ N.val // Function.Surjective f}) := by
    let := N.property
    let : Finite (J →* U ⧸ N.val) := Finite.of_injective
      (fun f : J →* U ⧸ N.val => (f : J → U ⧸ N.val)) DFunLike.coe_injective
    infer_instance
  rw [OrbitQuotientMap,Nat.card_sigma]
  apply (Finset.sum_le_sum (fun N _ => haxis N)).trans_eq
  rw [Finset.sum_mul]

/-- info: 'Erdos1162.nine_diagonal_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_diagonal_quotient_maps_le

end Erdos1162
