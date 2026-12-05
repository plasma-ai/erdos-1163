module

public import Erdos1162.BinaryExtraspecialCarryWords
public import Erdos1162.ExtraspecialEightCensus
public import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Carry generators of the extraspecial top

`closure_carryGenerator_actions_eq_finBlock` shows that the four carry generators generate the
relabelled extraspecial group. For a homomorphism `φ : G → H`, suppose every element of `ker φ`
squares to one and a family in `G` maps to generators of the image of `φ`. If the square of every
member of the family lies in the commutator subgroup, `abelianization_sq_eq_one_of_lifts` shows that
every element of the abelianization of `G` squares to one.
-/

public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock TreeSylowEight

/-- The tree word of a product of carry generators, the leftmost letter acting last. -/
private def lettersWord (l : List (Fin 4)) : Fin 128 :=
  l.foldr (fun i acc => product (carryGenerator i) acc) 0

/-- Letters for `g₀ᵃ g₁ᵇ g₂ᶜ g₃ᵈ`, preceded by the central word `g₀ g₂ g₀ g₂` when `e`
holds. -/
private def monomialLetters (a b c d e : Bool) : List (Fin 4) :=
  (if e then [0, 2, 0, 2] else []) ++ (if a then [0] else []) ++ (if b then [1] else []) ++
    (if c then [2] else []) ++ (if d then [3] else [])

/-- Each of the thirty-two marked words is a monomial in the carry generators. -/
private theorem masked_word_eq_monomial : ∀ w : Fin 128, blockWordMask.testBit w.val = true →
    ∃ a b c d e : Bool, lettersWord (monomialLetters a b c d e) = w := by
  decide +kernel

private theorem carryGenerator_masked : ∀ i : Fin 4,
    blockWordMask.testBit (carryGenerator i).val = true := by
  decide +kernel

private theorem action_lettersWord_mem (l : List (Fin 4)) :
    action (word (lettersWord l)) ∈
      Subgroup.closure (Set.range fun i : Fin 4 => action (word (carryGenerator i))) := by
  induction l with
  | nil =>
    rw [show lettersWord [] = 0 from rfl, word_zero, map_one]
    exact Subgroup.one_mem _
  | cons i l ih =>
    rw [show lettersWord (i :: l) = product (carryGenerator i) (lettersWord l) from rfl,
      word_product, map_mul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) ih

/-- The four carry generators generate the relabelled extraspecial group. -/
theorem closure_carryGenerator_actions_eq_finBlock :
    Subgroup.closure (Set.range fun i : Fin 4 => action (word (carryGenerator i))) = finBlock := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact mem_finBlock_iff_exists_masked_word.mpr ⟨_, carryGenerator_masked i, rfl⟩
  · intro g hg
    obtain ⟨w, hw, rfl⟩ := mem_finBlock_iff_exists_masked_word.mp hg
    obtain ⟨a, b, c, d, e, rfl⟩ := masked_word_eq_monomial w hw
    exact action_lettersWord_mem _

end Erdos1162.ExtraspecialBinaryModule

namespace Erdos1162

/-- If lifts of generators of the image of `φ` square into the commutator subgroup and the
kernel of `φ` has exponent two, then the abelianization has exponent two. -/
theorem abelianization_sq_eq_one_of_lifts {G H J : Type*} [Group G] [Group H]
    (φ : G →* H) (lift : J → G)
    (hspan : Subgroup.closure (Set.range fun j => φ (lift j)) = φ.range)
    (hkerSq : ∀ k : φ.ker, k ^ 2 = 1) (hliftSq : ∀ j, lift j ^ 2 ∈ commutator G) :
    ∀ a : Abelianization G, a ^ 2 = 1 := by
  let square : G →* Abelianization G := (powMonoidHom 2).comp Abelianization.of
  have hkernel : φ.ker ≤ square.ker := by
    intro g hg
    change Abelianization.of g ^ 2 = 1
    have hsq : g ^ 2 = 1 := congrArg Subtype.val (hkerSq ⟨g, hg⟩)
    rw [← map_pow, hsq, map_one]
  have himage : φ.range ≤ square.ker.map φ := by
    rw [← hspan, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    refine Subgroup.mem_map.mpr ⟨lift j, ?_, rfl⟩
    change Abelianization.of (lift j) ^ 2 = 1
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp (by simpa only [Abelianization.ker_of] using hliftSq j)
  intro a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  change g ∈ square.ker
  rw [← Subgroup.comap_map_eq_self hkernel]
  exact himage ⟨g, rfl⟩

end Erdos1162
