module

public import Erdos1162.NineAffineDeletion
public import Erdos1162.NineSevenCycleComparator

/-!
# Trichotomy for primitive nine-point actions

`primitive_nine_affine_or_strict_cover_or_two_prime` shows that a primitive subgroup of `S₉` is a
primitive affine action (`IsPrimitiveAffineNineAction`), has a strict semisimple cover
(`HasStrictSemisimpleCover`), or has a nonabelian minimal normal subgroup of order `2^a·3^b`.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- A primitive action on nine points lies in the checked affine or strict
semisimple family, unless a nonabelian minimal normal subgroup has order
involving only two and three. -/
theorem primitive_nine_affine_or_strict_cover_or_two_prime
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9)) :
    IsPrimitiveAffineNineAction U ∨ HasStrictSemisimpleCover U ∨
    ∃ M : Subgroup U, M.Normal ∧ ¬ IsMulCommutative M ∧
      (∀ N : Subgroup U, N.Normal → N ≤ M → N = ⊥ ∨ N = M) ∧
      ∃ a b : ℕ, Nat.card M = 2^a*3^b := by
  let := hU
  obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 9) 1
  have hg' : g ≠ 1 := by
    intro he
    rw [he,one_smul] at hg
    exact (by decide : (0 : Fin 9) ≠ 1) hg
  let : Nontrivial U := ⟨⟨g,1,hg'⟩⟩
  obtain ⟨M,hM,hne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hM
  by_cases hc : IsMulCommutative M
  · exact Or.inl ⟨hU,M,hM,hc,hne,hmin⟩
  rcases hasStrictSemisimpleCover_or_card_two_three_of_primitive_nine U hU M hmin hc with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨M,hM,hc,hmin,h⟩)

/-- info: 'Erdos1162.primitive_nine_affine_or_strict_cover_or_two_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nine_affine_or_strict_cover_or_two_prime

end Erdos1162
