module

public import Erdos1162.OddMarkedNormalAxes
public import Erdos1162.ThreePairSixDeletion
import all Erdos1162.BinaryCharacterHotTail
import all Erdos1162.FiveActionDeletion
import all Erdos1162.ThreePairAlternatingProductEven
import all Erdos1162.ThreePairSymmetricProductCount
import Mathlib.Tactic

/-!
# Odd forward bound for six points in three pairs

`three_pair_six_odd_polynomial`: if the even remainder has polynomial forward bounds, then at odd
degrees the subgroups inducing a transitive six-point action with minimal blocks of two points
satisfy the odd polynomial forward bound. The central products `S_4 × C₂` and `A_4 × C₂` are handled
separately.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators commutatorElement

namespace Erdos1162

local notation "S4" => Perm (Fin 4)
local notation "S3" => Perm (Fin 3)

local instance finiteThreePairOddMonoidHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem symmetric_four_binary_odd_quotient_sum_le :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ b : ℕ,
      (∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J (S4 × Multiplicative (ZMod 2))):ℝ)) ≤
        A*Nat.card {H : Subgroup (Perm (Fin (b+5))) // SafeOddSupportPredecessor H} +
          D*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (Subgroup (Perm (Fin (b+2)))) := by
  classical
  let axes : ℝ := Nat.card {N : Subgroup (S4 × Multiplicative (ZMod 2)) // N.Normal}
  let aut : ℝ := Nat.card (S4 ≃* S4)
  refine ⟨axes,axes*aut,by positivity,by positivity,?_⟩
  intro b
  obtain ⟨f,hf⟩ := symmetricThree_binary_faithful_five
  have h₅ : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2))):ℝ)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+5))) // SafeOddSupportPredecessor H} := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2)))) ≤
        Nat.card {H : Subgroup (Perm (Fin (b+5))) // SafeOddSupportPredecessor H} by
      simp_rw [orbit_quotient_maps_congr _ (MonoidHom.ofInjective hf)]
      exact card_odd_local_quotient_maps_sum_le_safe_predecessors (by decide : Odd 5) f.range)
  have h₂ : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (J →* Multiplicative (ZMod 2)):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+2)))) := by
    have h := orbitQuotientMap_tail_le b 2 0 0 (⊤ : Subgroup (Perm (Fin 2)))
    simp only [pow_zero,one_mul,zero_le,ite_true] at h
    have hh := Finset.sum_le_sum fun (J : Subgroup (Perm (Fin b))) (_ : J ∈ Finset.univ) =>
      binary_character_card_le_quotient_maps J
    exact_mod_cast hh.trans h
  have haxis (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J (S4 × Multiplicative (ZMod 2))):ℝ) ≤ axes*
        (Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2))) +
          aut*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (J →* Multiplicative (ZMod 2))) := by
    let : Fintype {N : Subgroup (S4 × Multiplicative (ZMod 2)) // N.Normal} := Fintype.ofFinite _
    rw [OrbitQuotientMap,Nat.card_sigma,Nat.cast_sum]
    apply (Finset.sum_le_sum fun N _ => by
      let := N.property
      exact symmetric_four_binary_axis_weight J N.val).trans_eq
    simp only [axes,aut,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  apply (Finset.sum_le_sum fun J _ => haxis J).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₅ (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (by positivity))).trans_eq (by ring)

private theorem symmetric_four_binary_odd_polynomial (U : Subgroup (Perm (Fin 6)))
    (e : U ≃* S4 × Multiplicative (ZMod 2)) (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨A,D,hA,hD,hcount⟩ := symmetric_four_binary_odd_quotient_sum_le
  apply odd_polynomial_of_additive_marked_predecessor
    (by decide : 2 ≤ 6) (by decide : Even 6) U 2 (by decide)
    hA hD (a := 1/4) (by norm_num) (by norm_num) _ heven
  filter_upwards [] with b
  intro _
  simpa only [orbit_quotient_maps_congr _ e,show (6:ℕ)-1=5 by decide] using hcount b

private theorem alternating_four_binary_odd_polynomial {C : Type} [Group C] [Finite C]
    (π : alternatingGroup (Fin 4) →* C) (hπ : Function.Surjective π) (hC : Nat.card C = 3)
    (hminimal : ∀ M : Subgroup (alternatingGroup (Fin 4)), M.Normal → M ≠ ⊥ → π.ker ≤ M)
    (habsorb : π.ker ≤ ⁅(⊤ : Subgroup (alternatingGroup (Fin 4))),π.ker⁆)
    (U : Subgroup (Perm (Fin 6))) (e : U ≃* ThreePairAlternatingProduct)
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let D : ℝ := Nat.card (ThreePairAlternatingProduct ≃* ThreePairAlternatingProduct)
  apply odd_local_action_polynomial_of_proper_quotients (by decide : 2 ≤ 6) (by decide : Even 6) U
    (D := D) (a := 8/15) (Nat.cast_nonneg _) (by norm_num) (by norm_num) _ _ heven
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
    rw [epi_card_congr_target (J := J) e]
    exact epimorphism_card_le_of_power_character 2 threePairAlternatingCore
      threePairAlternatingCore_square threePairAlternatingCore_contains_cube
      threePairAlternatingCore_centralizer_le threePairAlternatingCharacter
      threePairAlternatingCharacter_separates J

/-- At odd ambient degrees every actual six-point action on three pairs
satisfies the polynomial forward bound from the even remainder estimate. -/
theorem three_pair_six_odd_polynomial (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H) := by
  let T := {U : Subgroup (Perm (Fin 6)) // HasOriginalThreePairSixModel U}
  have hrows := odd_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val) (fun U => by
      obtain ⟨ht,x,B,hB,hsize⟩ := U.property
      let := ht
      rcases threePairSixClassification_of_card_fibre_eq_two hB hsize with hc | ⟨f,hf⟩ | ⟨e⟩ | ⟨e⟩ | ⟨e⟩
      · let := hc
        obtain ⟨K,hK,hrow⟩ := cyclic_local_action_recurrence (by decide : 6 ≤ 6) U.val
        have h := forward_row_of_strict_quotient_recurrence (by decide : 0 < 6) U.val hK hrow
        exact exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ))
          (h.mono fun _ hn _ => hn)
      · let i := Fin.castLEEmb (by decide : 4 ≤ 5)
        exact odd_local_action_polynomial_of_faithful_predecessor
          (by decide : 2 ≤ 6) (by decide : Even 6) U.val ((Perm.viaEmbeddingHom i).comp f)
          ((Perm.viaEmbeddingHom_injective i).comp hf) heven
      · obtain ⟨f,hf⟩ := symmetricThree_binary_faithful_five
        exact odd_local_action_polynomial_of_faithful_predecessor
          (by decide : 2 ≤ 6) (by decide : Even 6) U.val (f.comp e.some.toMonoidHom)
          (hf.comp e.some.injective) heven
      · obtain ⟨π,hπ,hmin,habsorb⟩ := alternating_four_ternary_quotient
        have hc : Nat.card (Multiplicative (ZMod 3)) = 3 :=
          (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3)
        exact alternating_four_binary_odd_polynomial π hπ hc hmin habsorb U.val e.some heven
      · exact symmetric_four_binary_odd_polynomial U.val e.some heven)
  apply hrows.mono
  rintro n _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.three_pair_six_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.three_pair_six_odd_polynomial
