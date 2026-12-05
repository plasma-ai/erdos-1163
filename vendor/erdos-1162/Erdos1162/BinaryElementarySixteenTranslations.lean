module

public import Erdos1162.AlgebraicNormalForm
public import Erdos1162.LeadingMonomials
public import Erdos1162.ElementaryBinaryActionChart
public import Erdos1162.CyclicBlockCoordinateExistence

/-!
# Lifts of the four Boolean translations on sixteen blocks

`CyclicBlockCoordinates.exists_elementary_sixteen_translations` shows that when the transitive block
top on sixteen blocks is elementary abelian, there is a numbering of the blocks by four-bit labels
in which each of the four Boolean translations is realized by an element of the original group.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace Erdos1162

open AlgebraicNormalForm

private def fourBitVector : Fin 16 ≃ (Fin 4 → ZMod 2) where
  toFun x := fun j => if x.val.testBit j.val then 1 else 0
  invFun v := ⟨(∑ j : Fin 4, (v j).val * 2^j.val) % 16, Nat.mod_lt _ (by decide)⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem fourBitVector_flip : ∀ i : Fin 4, ∀ j : Fin 16,
    fourBitVector (translate j i) = Pi.single i 1 + fourBitVector j := by decide +kernel

/-- The four Boolean translations lift to genuine original permutations
when the sixteen-point top is elementary abelian. -/
theorem CyclicBlockCoordinates.exists_elementary_sixteen_translations
    {X I : Type} [Finite I] {U : Subgroup (Equiv.Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [MulAction.IsPretransitive F.blockPerm.range I]
    (h16 : Nat.card I = 16) (hpow : ∀ u : U, (F.blockPerm u)^2 = 1) :
    ∃ e : I ≃ Fin 16, ∀ i : Fin 4, ∃ u : U,
      ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i) := by
  let x : I := Classical.choice (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  have hsq (g : F.blockPerm.range) : g^2 = 1 := by
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    exact Subtype.ext (hpow u)
  obtain ⟨e,c,hc⟩ := elementaryBinary_action_chart x 4 (show Nat.card I = 2^4 from h16) hsq
  let d := e.trans fourBitVector.symm
  refine ⟨d, ?_⟩
  intro i
  obtain ⟨g,hg⟩ := c.surjective (Multiplicative.ofAdd (Pi.single i 1))
  obtain ⟨u,hu⟩ := F.blockPerm.rangeRestrict_surjective g
  refine ⟨u⁻¹, ?_⟩
  intro j
  rw [inv_inv]
  apply e.injective
  have he (j : Fin 16) : e (d.symm j) = fourBitVector j := e.apply_symm_apply _
  have hh : F.blockPerm u (d.symm j) = g • d.symm j :=
    congrArg (fun t : F.blockPerm.range => t.val (d.symm j)) hu
  rw [hh, hc, hg, he, he, fourBitVector_flip]
  rfl

end Erdos1162
