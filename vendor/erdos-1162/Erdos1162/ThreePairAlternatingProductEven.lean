module

public import Erdos1162.EvenPredecessorNormalAxes
public import Erdos1162.PowerCharacterEpimorphisms
public import Erdos1162.ThreePairAlternatingCore
public import Erdos1162.ThreePairCentralQuotients
public import Erdos1162.ThreePairSixFiveLabel
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic

/-!
# Even forward bound for the product of A_4 with a group of order two

`alternating_four_binary_even_polynomial` gives the even polynomial forward bound for subgroups
inducing `U ≤ S_6` with `U ≅ A_4 × C₂`, given a surjection from `A_4` onto a group of order three
whose kernel lies in every nontrivial normal subgroup and in its own commutator with `A_4`. Every
proper quotient of `U` then acts faithfully on five labels, and the epimorphisms onto `U` are
counted through the separating character of the binary core.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped commutatorElement

namespace Erdos1162

local instance finiteThreePairMonoidHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem permutation_embedding_of_degree_le {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G ≤ n) : ∃ f : G →* Perm (Fin n), Function.Injective f :=
  let e := (Finite.equivFin G).toEmbedding.trans (Fin.castLEEmb hG)
  ⟨(Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G),
    (Perm.viaEmbeddingHom_injective e).comp MulAction.toPerm_injective⟩

private theorem cyclic_six_cover_faithful_five {C T : Type} [Group C] [Group T] [Finite C] [Finite T]
    (hC : Nat.card C = 3) (q : C × (Multiplicative (ZMod 2)) →* T) (hq : Function.Surjective q) :
    ∃ f : T →* Perm (Fin 5), Function.Injective f := by
  let : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  have hb : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have h6 : Nat.card (C × (Multiplicative (ZMod 2))) = 6 := by rw [Nat.card_prod,hC,hb]
  have ht : Nat.card T ≤ 6 := (Nat.card_le_card_of_surjective q hq).trans_eq h6
  by_cases h : Nat.card T = 6
  · let e := (MulEquiv.ofBijective q ((Nat.bijective_iff_surjective_and_card q).mpr
      ⟨hq,h6.trans h.symm⟩)).symm
    obtain ⟨p,hp⟩ := permutation_embedding_of_degree_le (show Nat.card C ≤ 3 by omega)
    obtain ⟨g,hg⟩ := symmetricThree_binary_faithful_five
    let q' := p.prodMap (MonoidHom.id (Multiplicative (ZMod 2)))
    have hq' : Function.Injective q' := Function.Injective.prodMap hp Function.injective_id
    exact ⟨g.comp (q'.comp e.toMonoidHom),hg.comp (hq'.comp e.injective)⟩
  · exact permutation_embedding_of_degree_le (by omega)

private theorem alternating_product_proper_quotient_five {C : Type} [Group C] [Finite C]
    (π : alternatingGroup (Fin 4) →* C) (hπ : Function.Surjective π) (hC : Nat.card C = 3)
    (hminimal : ∀ M : Subgroup (alternatingGroup (Fin 4)), M.Normal → M ≠ ⊥ → π.ker ≤ M)
    (habsorb : π.ker ≤ ⁅(⊤ : Subgroup (alternatingGroup (Fin 4))),π.ker⁆)
    (N : Subgroup ThreePairAlternatingProduct) [N.Normal] (hN : N ≠ ⊥) :
    ∃ f : (ThreePairAlternatingProduct ⧸ N) →* Perm (Fin 5), Function.Injective f := by
  rcases central_binary_product_quotient_cases π hπ hminimal habsorb N with ⟨f,hf⟩ | ⟨e⟩ | ⟨e⟩
  · exact cyclic_six_cover_faithful_five hC f hf
  · let e := e.some
    let u := Fin.castLEEmb (by decide : 4 ≤ 5)
    have he := Subtype.val_injective.comp e.injective
    exact ⟨(Perm.viaEmbeddingHom u).comp ((alternatingGroup (Fin 4)).subtype.comp e.toMonoidHom),
      (Perm.viaEmbeddingHom_injective u).comp he⟩
  · let e := e.some
    have hi : N.index = Nat.card ThreePairAlternatingProduct :=
      N.index_eq_card.trans (Nat.card_congr e.toEquiv)
    have hmul : Nat.card N * N.index = 1 * N.index := by
      rw [N.card_mul_index,hi,one_mul]
    have he : Nat.card N = 1 := Nat.eq_of_mul_eq_mul_right
      (by rw [hi]; exact Nat.card_pos) hmul
    exact (hN ((Subgroup.eq_bot_iff_card N).mpr he)).elim

/-- The actual alternating central product has an unconditional even row once
its ternary quotient and minimal binary subgroup are identified. -/
theorem alternating_four_binary_even_polynomial {C : Type} [Group C] [Finite C]
    (π : alternatingGroup (Fin 4) →* C) (hπ : Function.Surjective π) (hC : Nat.card C = 3)
    (hminimal : ∀ M : Subgroup (alternatingGroup (Fin 4)), M.Normal → M ≠ ⊥ → π.ker ≤ M)
    (habsorb : π.ker ≤ ⁅(⊤ : Subgroup (alternatingGroup (Fin 4))),π.ker⁆)
    (U : Subgroup (Perm (Fin 6))) (e : U ≃* ThreePairAlternatingProduct) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let D : ℝ := Nat.card (ThreePairAlternatingProduct ≃* ThreePairAlternatingProduct)
  apply even_local_action_polynomial_of_proper_quotients (by decide : 2 ≤ 6) U
    (D := D) (a := 8/15) (Nat.cast_nonneg _) (by norm_num) (by norm_num)
  · intro N hnormal hN
    let M := N.map e.toMonoidHom
    let : M.Normal := hnormal.map e.toMonoidHom e.surjective
    have hM : M ≠ ⊥ := by
      intro h
      apply hN
      apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
      exact h.trans (Subgroup.map_bot e.toMonoidHom).symm
    obtain ⟨f,hf⟩ := alternating_product_proper_quotient_five π hπ hC hminimal habsorb M hM
    let e₀ := QuotientGroup.congr N M e rfl
    exact ⟨f.comp e₀.toMonoidHom,hf.comp e₀.injective⟩
  · filter_upwards [] with b
    intro J
    let : IsCyclic (Multiplicative (ZMod 2)) := inferInstance
    let f (u : {f : J →* U // Function.Surjective f}) :
        {f : J →* ThreePairAlternatingProduct // Function.Surjective f} :=
      ⟨e.toMonoidHom.comp u.val,e.surjective.comp u.property⟩
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      apply MonoidHom.ext
      intro q
      exact e.injective (DFunLike.congr_fun (congrArg Subtype.val he) q)
    have hraw := epimorphism_card_le_of_power_character 2 threePairAlternatingCore
      threePairAlternatingCore_square threePairAlternatingCore_contains_cube
      threePairAlternatingCore_centralizer_le threePairAlternatingCharacter
      threePairAlternatingCharacter_separates J
    exact (by exact_mod_cast Nat.card_le_card_of_injective f hf :
      (Nat.card {f : J →* U // Function.Surjective f}:ℝ) ≤
        Nat.card {f : J →* ThreePairAlternatingProduct // Function.Surjective f}).trans hraw

end Erdos1162
