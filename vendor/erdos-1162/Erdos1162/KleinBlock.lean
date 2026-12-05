module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-!
# The Klein four block on four points

Defines `kleinBlock`, the identity and the three double transpositions of `Fin 4`, which is normal
in `S_4` (`normalizer_kleinBlock`), has order four and acts regularly on the four points
(`kleinBlock_regular`). It is isomorphic to `(ZMod 2)^2` (`kleinBlockBinaryEquiv`), and its quotient
map `kleinBlockQuotient`, contributing two binary coordinates to the orbit quotient, is surjective
with trivial kernel.
-/

@[expose] public section

open Equiv Equiv.Perm

namespace Erdos1162

/-- The identity and the three double transpositions acting on four points. -/
def kleinBlock : Subgroup (Perm (Fin 4)) :=
  (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype

theorem normalizer_kleinBlock : Subgroup.normalizer (kleinBlock : Set (Perm (Fin 4))) = ⊤ := by
  let := alternatingGroup.characteristic_kleinFour (α := Fin 4) (by simp)
  exact Subgroup.normalizer_eq_top (H := (alternatingGroup.kleinFour (Fin 4)).map
    (alternatingGroup (Fin 4)).subtype)

private theorem mem_kleinBlock_of_double_swap {x y z t : Fin 4} (h : [x, y, z, t].Nodup) :
    swap x y * swap z t ∈ kleinBlock := by
  let g := swap x y * swap z t
  have hc : g.cycleType = {2, 2} := cycleType_swap_mul_swap_of_nodup h
  have hA : g ∈ alternatingGroup (Fin 4) := by
    simp [mem_alternatingGroup, sign_of_cycleType, hc, ← Units.val_inj]
  exact ⟨⟨g, hA⟩, Subgroup.subset_closure hc, rfl⟩

/-- The Klein four block acts transitively on its four points. -/
theorem kleinBlock_transitive (x y : Fin 4) : ∃ g : kleinBlock, g.val x = y := by
  have hzero (z : Fin 4) : ∃ g : kleinBlock, g.val 0 = z := by
    fin_cases z
    · exact ⟨1, rfl⟩
    · exact ⟨⟨swap 0 1 * swap 2 3, mem_kleinBlock_of_double_swap (by decide)⟩, by decide⟩
    · exact ⟨⟨swap 0 2 * swap 1 3, mem_kleinBlock_of_double_swap (by decide)⟩, by decide⟩
    · exact ⟨⟨swap 0 3 * swap 1 2, mem_kleinBlock_of_double_swap (by decide)⟩, by decide⟩
  obtain ⟨a, ha⟩ := hzero x
  obtain ⟨b, hb⟩ := hzero y
  refine ⟨b * a⁻¹, ?_⟩
  change b.val (a.val.symm x) = y
  rwa [← ha, a.val.symm_apply_apply]

noncomputable def kleinBlockBinaryEquiv :
    kleinBlock ≃* Multiplicative (Fin 2 → ZMod 2) := by
  let K := alternatingGroup.kleinFour (Fin 4)
  let A := alternatingGroup (Fin 4)
  letI : IsKleinFour K := alternatingGroup.kleinFour_isKleinFour (by simp)
  let e : K ≃* Multiplicative (ZMod 2 × ZMod 2) := Classical.choice IsKleinFour.nonempty_mulEquiv
  exact ((K.equivMapOfInjective A.subtype A.subtype_injective).symm.trans e).trans
    (AddEquiv.toMultiplicative (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).symm.toAddEquiv)

theorem card_kleinBlock : Nat.card kleinBlock = 4 := by
  rw [Nat.card_congr kleinBlockBinaryEquiv.toEquiv]
  change Nat.card (Fin 2 → ZMod 2) = 4
  simp

/-- For each ordered pair of vertices exactly one block element carries the first to the second. -/
theorem kleinBlock_regular (x : Fin 4) : Function.Bijective (fun g : kleinBlock => g.val x) := by
  classical
  let := Fintype.ofFinite kleinBlock
  apply (Fintype.bijective_iff_surjective_and_card _).2
  exact ⟨kleinBlock_transitive x, by rw [← Nat.card_eq_fintype_card, Fintype.card_fin, card_kleinBlock]⟩

/-- The Klein four block contributes two binary coordinates to the orbit quotient. -/
noncomputable def kleinBlockQuotient : kleinBlock →* Multiplicative (Fin 2 → ZMod 2) :=
  kleinBlockBinaryEquiv.toMonoidHom

theorem kleinBlockQuotient_surjective : Function.Surjective kleinBlockQuotient :=
  kleinBlockBinaryEquiv.surjective

theorem card_ker_kleinBlockQuotient : Nat.card kleinBlockQuotient.ker = 1 := by
  rw [kleinBlockQuotient.ker_eq_bot_iff.mpr kleinBlockBinaryEquiv.injective]
  simp

end Erdos1162
