module

public import Erdos1162.JointCharacterBudget
public import Erdos1162.PrimeCharacterBound
import all Erdos1162.JointCharacterBudget

/-!
# Joint budget for characters of orders two, three and seven

For `d ≥ 1` and `J ≤ S_b`, `exists_bounded_index_joint_character_budget_two_three_seven` gives
positive integers `A₂`, `A₃` and `A₇` with `(A₂A₃A₇)^3 ≤ 3^b` and `A₂ ≤ 2^⌊b/2⌋`. For each
`p ∈ {2,3,7}`, every subgroup of index at most `d` in `J` has at most `p^(d²)Aₚ` homomorphisms to
the additive group of `ZMod p`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

local instance finitePrimeTripleCharacterMonoidHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- The three prime character groups use one permutation abelianization budget. -/
private theorem joint_character_cube_le {b : ℕ} (F : Subgroup (Perm (Fin b))) :
    (Nat.card (F →* Multiplicative (ZMod 2)) *
      Nat.card (F →* Multiplicative (ZMod 3)) *
      Nat.card (F →* Multiplicative (ZMod 7)))^3 ≤ 3^b := by
  let C₂ := Multiplicative (ZMod 2)
  let C₃ := Multiplicative (ZMod 3)
  let C₇ := Multiplicative (ZMod 7)
  let : IsCyclic (C₂ × C₃) := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
    simp only [C₂,C₃,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    decide⟩
  let T := (C₂ × C₃) × C₇
  let : IsCyclic T := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
    simp only [C₂,C₃,C₇,Nat.card_prod,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    decide⟩
  let f : ((F →* C₂) × (F →* C₃)) × (F →* C₇) → (F →* T) :=
    fun χ => (χ.1.1.prod χ.1.2).prod χ.2
  have hf : Function.Injective f := by
    intro χ ψ he
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · apply MonoidHom.ext
      intro x
      exact congrArg (fun y : T => y.1.1) (DFunLike.congr_fun he x)
    · apply MonoidHom.ext
      intro x
      exact congrArg (fun y : T => y.1.2) (DFunLike.congr_fun he x)
    · apply MonoidHom.ext
      intro x
      exact congrArg (fun y : T => y.2) (DFunLike.congr_fun he x)
  have hcount := (Nat.card_le_card_of_injective f hf).trans
    ((Nat.card_congr (Abelianization.lift : (F →* T) ≃ (Abelianization F →* T))).le.trans card_hom_to_cyclic_le)
  simp only [Nat.card_prod] at hcount
  exact (Nat.pow_le_pow_left hcount 3).trans (by
    simpa only [Nat.card_fin] using card_abelianization_pow_three_le_three_pow (G := F) (Y := Fin b))

private theorem triple_intersection_index_le {G : Type} [Group G] [Finite G]
    {J A B C : Subgroup G} {d : ℕ} (hA : A ≤ J)
    (hB : B.relIndex J ≤ d) (hC : C.relIndex J ≤ d) :
    ((A ⊓ B) ⊓ C).relIndex A ≤ d*d := by
  have hAB : (A ⊓ B).relIndex A ≤ d := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_le_of_le_right hA Subgroup.index_ne_zero_of_finite).trans hB
  have hABC : ((A ⊓ B) ⊓ C).relIndex (A ⊓ B) ≤ d := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_le_of_le_right (inf_le_left.trans hA)
      Subgroup.index_ne_zero_of_finite).trans hC
  rw [← Subgroup.relIndex_mul_relIndex ((A ⊓ B) ⊓ C) (A ⊓ B) A inf_le_left inf_le_left]
  exact Nat.mul_le_mul hABC hAB

/-- Bounded-index binary, ternary and septenary character maxima can all be
charged to the same faithful subgroup of the exterior. -/
theorem exists_bounded_index_joint_character_budget_two_three_seven
    {b : ℕ} (J : Subgroup (Perm (Fin b))) (d : ℕ) (hd : 1 ≤ d) :
    ∃ M₂ M₃ M₇ A₂ A₃ A₇ : ℕ,
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ d →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
        Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃ ∧
        Nat.card (F →* Multiplicative (ZMod 7)) ≤ M₇) ∧
      M₂ ≤ 2^(d*d)*A₂ ∧ M₃ ≤ 3^(d*d)*A₃ ∧ M₇ ≤ 7^(d*d)*A₇ ∧
      0 < A₂ ∧ 0 < A₃ ∧ 0 < A₇ ∧ (A₂*A₃*A₇)^3 ≤ 3^b ∧ A₂ ≤ 2^(b/2) := by
  classical
  let P := {F : Subgroup (Perm (Fin b)) // F ≤ J ∧ F.relIndex J ≤ d}
  let : Fintype P := Fintype.ofFinite _
  let j : P := ⟨J,le_rfl,by simpa using hd⟩
  have hne : (Finset.univ : Finset P).Nonempty := ⟨j,Finset.mem_univ j⟩
  let chars (p : ℕ) (F : Subgroup (Perm (Fin b))) := Nat.card (F →* Multiplicative (ZMod p))
  obtain ⟨F₂,_,h₂⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 2 F.val) hne
  obtain ⟨F₃,_,h₃⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 3 F.val) hne
  obtain ⟨F₇,_,h₇⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 7 F.val) hne
  let F := (F₂.val ⊓ F₃.val) ⊓ F₇.val
  have hle₂ : F ≤ F₂.val := inf_le_left.trans inf_le_left
  have hle₃ : F ≤ F₃.val := inf_le_left.trans inf_le_right
  have hle₇ : F ≤ F₇.val := inf_le_right
  have hi₂ : F.relIndex F₂.val ≤ d*d :=
    triple_intersection_index_le F₂.property.1 F₃.property.2 F₇.property.2
  have hi₃ : F.relIndex F₃.val ≤ d*d := by
    simpa only [F,inf_comm F₃.val F₂.val] using
      (triple_intersection_index_le F₃.property.1 F₂.property.2 F₇.property.2)
  have hi₇ : F.relIndex F₇.val ≤ d*d := by
    simpa only [F,inf_assoc,inf_comm F₇.val (F₂.val ⊓ F₃.val)] using
      (triple_intersection_index_le F₇.property.1 F₂.property.2 F₃.property.2)
  have cap (p : ℕ) (hp : 0 < p) (S : P) (hle : F ≤ S.val)
      (hi : F.relIndex S.val ≤ d*d) : chars p S.val ≤ p^(d*d)*chars p F := by
    let : NeZero p := ⟨hp.ne'⟩
    apply (card_hom_le_card_relative_restriction_mul
      (T := Multiplicative (ZMod p)) hle).trans
    simp only [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    rw [mul_comm (p^(d*d))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hi)
  have hbinary : chars 2 F ≤ 2^(b/2) := permutation_prime_character_card_le Nat.prime_two F
  refine ⟨chars 2 F₂.val,chars 3 F₃.val,chars 7 F₇.val,chars 2 F,chars 3 F,chars 7 F,
    ?_,cap 2 (by decide) F₂ hle₂ hi₂,cap 3 (by decide) F₃ hle₃ hi₃,
    cap 7 (by decide) F₇ hle₇ hi₇,Nat.card_pos,Nat.card_pos,Nat.card_pos,
    joint_character_cube_le F,hbinary⟩
  intro K hle hindex
  let k : P := ⟨K,hle,hindex⟩
  exact ⟨h₂ k (Finset.mem_univ k),h₃ k (Finset.mem_univ k),h₇ k (Finset.mem_univ k)⟩

end Erdos1162

/-- info: 'Erdos1162.exists_bounded_index_joint_character_budget_two_three_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_bounded_index_joint_character_budget_two_three_seven
