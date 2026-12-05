module

public import Erdos1162.CyclicOrbitDeletion
public import Erdos1162.ThreePairSixFiveLabel
public import Erdos1162.ThreePairSixModels
import all Erdos1162.CyclicOrbitDeletion
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic

/-!
# Even forward bound for six points in three pairs

`HasOriginalThreePairSixAction` says that a subgroup induces a transitive group `U ≤ S_6` with
minimal blocks of two points on a marked orbit. `three_pair_six_easy_even_polynomial` gives the even
polynomial forward bound when `U` is cyclic, embeds in `S_4` or is isomorphic to `S_3 × C₂`.
`three_pair_six_even_polynomial_of_central_products` reduces the even bound for all three-pair
actions to the two products `A_4 × C₂` and `S_4 × C₂`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction

namespace Erdos1162

/-- A literal six-point action with a minimal block of size two. -/
def HasOriginalThreePairSixModel (U : Subgroup (Perm (Fin 6))) : Prop :=
  ∃ h : IsPretransitive U (Fin 6), letI := h
    ∃ (x : Fin 6) (B : Set (Fin 6)), IsMinimalBlock U x B ∧ Nat.card B = 2

/-- The subgroup induces the action of an actual system of three pairs. -/
def HasOriginalThreePairSixAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 6)), HasOriginalThreePairSixModel U ∧ ∃ u, InducesLocalAction H u U

private theorem six_five_even_polynomial (U : Subgroup (Perm (Fin 6)))
    (f : U →* Perm (Fin 5)) (hf : Function.Injective f) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨K,hK,hrow⟩ := six_faithful_five_even_forward_row U f hf
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num) hrow

/-- Cyclic actions and actions admitting a faithful comparison on at most
five points give an unconditional even-degree row. -/
theorem three_pair_six_easy_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun n (H : Subgroup (Perm (Fin n))) =>
      ∃ U : Subgroup (Perm (Fin 6)),
        (IsCyclic U ∨
          (∃ f : U →* Perm (Fin 4), Function.Injective f) ∨
          Nonempty (U ≃* Perm (Fin 3) × Multiplicative (ZMod 2))) ∧
        ∃ u, InducesLocalAction H u U) := by
  let P (U : Subgroup (Perm (Fin 6))) := IsCyclic U ∨
    (∃ f : U →* Perm (Fin 4), Function.Injective f) ∨
    Nonempty (U ≃* Perm (Fin 3) × Multiplicative (ZMod 2))
  let T := {U : Subgroup (Perm (Fin 6)) // P U}
  have h := even_family_polynomial_exists_finite
    (fun (U : T) n (H : Subgroup (Perm (Fin n))) => ∃ u, InducesLocalAction H u U.val) (fun U => by
      rcases U.property with hc | ⟨f,hf⟩ | ⟨e⟩
      · let := hc
        exact cyclic_local_action_even_polynomial (by decide) U.val
      · let i := Fin.castLEEmb (by decide : 4 ≤ 5)
        exact six_five_even_polynomial U.val ((Perm.viaEmbeddingHom i).comp f)
          ((Perm.viaEmbeddingHom_injective i).comp hf)
      · obtain ⟨f,hf⟩ := symmetricThree_binary_faithful_five
        exact six_five_even_polynomial U.val (f.comp e.some.toMonoidHom) (hf.comp e.some.injective))
  apply h.mono
  rintro n _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

/-- Only the two central four-point products remain after the unconditional
even-degree comparison for the other actual three-pair actions. -/
theorem three_pair_six_even_polynomial_of_central_products
    (hA : ∀ U : Subgroup (Perm (Fin 6)), Nonempty (U ≃* alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) →
      EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U))
    (hS : ∀ U : Subgroup (Perm (Fin 6)), Nonempty (U ≃* Perm (Fin 4) × Multiplicative (ZMod 2)) →
      EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H) := by
  let P (U : Subgroup (Perm (Fin 6))) := Nonempty (U ≃* alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) ∨
    Nonempty (U ≃* Perm (Fin 4) × Multiplicative (ZMod 2))
  let T := {U : Subgroup (Perm (Fin 6)) // P U}
  have h := even_family_polynomial_exists_finite
    (fun (U : T) n (H : Subgroup (Perm (Fin n))) => ∃ u, InducesLocalAction H u U.val)
    (fun U => U.property.elim (hA U.val) (hS U.val))
  apply (three_pair_six_easy_even_polynomial.union h).mono
  rintro n he H ⟨U,⟨ht,x,B,hB,hsize⟩,u,hu⟩
  let := ht
  rcases threePairSixClassification_of_card_fibre_eq_two hB hsize with hc | hf | h3 | hA | hS
  · exact Or.inl ⟨U,Or.inl hc,u,hu⟩
  · exact Or.inl ⟨U,Or.inr (Or.inl hf),u,hu⟩
  · exact Or.inl ⟨U,Or.inr (Or.inr h3),u,hu⟩
  · exact Or.inr ⟨⟨U,Or.inl hA⟩,u,hu⟩
  · exact Or.inr ⟨⟨U,Or.inr hS⟩,u,hu⟩

end Erdos1162
