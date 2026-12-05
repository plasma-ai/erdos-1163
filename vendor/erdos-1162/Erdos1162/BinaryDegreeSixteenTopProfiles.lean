module

public import Erdos1162.BinaryProperNormalSaving
public import Erdos1162.DegreeEightTwoGroupExcess
import Mathlib.Tactic

/-!
# Normal generation over non-elementary eight-block tops

For a 2-group with a transitive, non-elementary top on eight pair blocks, every normal subgroup
needs at most six normal generators (`normalGen_le_six_of_nontrivial_square`). If the ambient rank
is at most five and the top is outside the conjugacy class of `ExtraspecialBlock.finBlock`, every
proper normal subgroup needs at most four. `top_conj_finBlock_of_excess_two_of_nontrivial_square`
shows that excess two in degree sixteen forces a transitive non-elementary top into that conjugacy
class.
-/

public section

open Equiv MulAction

namespace Erdos1162

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

/-- All normals over a non-elementary eight-point top have at most six
ambient normal generators. -/
theorem normalGen_le_six_of_nontrivial_square (hU : IsPGroup 2 U)
    (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1) (N : Subgroup U) [N.Normal] : normalGenerationNumber N ≤ 6 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  have hGt (x y : Fin 8) : ∃ g ∈ F.blockPerm.range, g x = y := by
    obtain ⟨g,hg⟩ := exists_smul_eq F.blockPerm.range x y
    exact ⟨g.val,g.property,hg⟩
  have htop := normalGenerationNumber_le_four_of_degree_eight (hU.of_surjective f hf) hGt (N.map f)
  have h := F.normalGen_le_quarter_add_top_of_nontrivial_square hU hsq N
  change normalGenerationNumber N ≤ Nat.card (Fin 8)/4 + normalGenerationNumber (N.map f) at h
  norm_num only [Nat.card_fin] at h
  omega

/-- Proper normals of an excess-one source save a generator when the actual
non-elementary top is outside the extraspecial conjugacy class. -/
theorem proper_normalGen_le_four_of_nonexceptional_top
    (hU : IsPGroup 2 U) (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1)
    (htop : ¬ ∃ p : Perm (Fin 8), F.blockPerm.range.map (MulAut.conj p).toMonoidHom =
      ExtraspecialBlock.finBlock) (hrank : Group.rank U ≤ 5)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) : normalGenerationNumber N ≤ 4 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  by_cases hfull : N.map f = ⊤
  · let : Group.IsNilpotent U := hU.isNilpotent
    have h := F.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hN
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  · have hGt (x y : Fin 8) : ∃ g ∈ F.blockPerm.range, g x = y := by
      obtain ⟨g,hg⟩ := exists_smul_eq F.blockPerm.range x y
      exact ⟨g.val,g.property,hg⟩
    have himage := (normalGenerationNumber_le_two_or_map_conj_eq_finBlock
      (hU.of_surjective f hf) hGt (N.map f) hfull).resolve_right htop
    have h := F.normalGen_le_quarter_add_top_of_nontrivial_square hU hsq N
    change normalGenerationNumber N ≤ Nat.card (Fin 8)/4 + normalGenerationNumber (N.map f) at h
    norm_num only [Nat.card_fin] at h
    omega

/-- The degree-sixteen excess-two profile with a non-elementary top forces
that actual top to be conjugate to the extraspecial block. -/
theorem top_conj_finBlock_of_excess_two_of_nontrivial_square (hU : IsPGroup 2 U)
    (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1) (hexcess : HasExcess U 16 2) :
    ∃ p : Perm (Fin 8), F.blockPerm.range.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock := by
  obtain ⟨N,hN,hrank⟩ := hexcess.1
  let : N.Normal := hN
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  have h := F.normalGen_le_quarter_add_top_of_nontrivial_square hU hsq N
  change normalGenerationNumber N ≤ Nat.card (Fin 8)/4 + normalGenerationNumber (N.map f) at h
  norm_num only [Nat.card_fin] at h
  have hn : normalGenerationNumber N = 6 := by
    norm_num at hrank
    exact_mod_cast hrank
  exact ((degreeEight_normalGen_le_three_or_conj_finBlock F.blockPerm.range
    (hU.of_surjective f hf) (N.map f)).resolve_left (by omega)).2

/-- info: 'Erdos1162.CyclicBlockCoordinates.proper_normalGen_le_four_of_nonexceptional_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proper_normalGen_le_four_of_nonexceptional_top

/-- info: 'Erdos1162.CyclicBlockCoordinates.top_conj_finBlock_of_excess_two_of_nontrivial_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms top_conj_finBlock_of_excess_two_of_nontrivial_square

end CyclicBlockCoordinates

end Erdos1162
