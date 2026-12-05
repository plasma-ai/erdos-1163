module

public import Erdos1162.WideOriginalBlockReduction
public import Erdos1162.BoundedEvenPrimitiveDeletion
public import Erdos1162.OddPrimitiveAffineDeletion
public import Erdos1162.OutsideEvenOrbitRecognition
import all Erdos1162.OutsideEvenOrbitRecognition

/-!
# Residual wide marked actions after the counted rows

Suppose all orbits of `H` have width below `c`, and some orbit of width `w ≥ 12` induces a group
that is neither a `2`-group nor a group containing `A_w`. If `H` lies outside the counted bounded
primitive, semisimple cover, nonabelian minimal block and quartet families,
`wide_nonbinary_mark_after_counted_rows` gives a mark of width `w` with such an induced group that
is imprimitive, has no strict semisimple cover and has a minimal block satisfying
`WideOriginalBlockCases`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The nonbinary mark survives all counted primitive, nonabelian block,
and residual quartet rows. The same local group and support carry the
remaining original block. -/
theorem wide_nonbinary_mark_after_counted_rows {n w c : ℕ} {H : Subgroup (Perm (Fin n))}
    (hw : 12 ≤ w) (hcut : HasOrbitCutoff c H) (hmark : HasNonbinaryNonalternatingOrbit w H)
    (hstrict : ¬ HasBoundedSemisimpleCoverAction c H)
    (heven : ¬ HasBoundedEvenPrimitiveAction c H) (hodd : ¬ HasBoundedOddPrimitiveAffineAction c H)
    (hprim : ¬ HasBoundedNonabelianPrimitiveAction c H) (hb : ¬ HasBoundedNonabelianMinimalBlockAction c H)
    (hq : ¬ (HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H)) :
    ∃ (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n) (ht : IsPretransitive U (Fin w)),
      letI := ht
      w < c ∧ InducesLocalAction H u U ∧ ¬ HasStrictSemisimpleCover U ∧ ¬ IsPGroup 2 U ∧ ¬ alternatingGroup (Fin w) ≤ U ∧
      ¬ IsPreprimitive U (Fin w) ∧
      ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U (⟨0,by omega⟩ : Fin w) B),
        WideOriginalBlockCases hB := by
  classical
  obtain ⟨U,u,ht,hu,hn,ha⟩ := hmark
  let := ht
  let x : Fin w := ⟨0,by omega⟩
  have hwc := induced_transitive_width_lt_cutoff u x hu ht hcut
  let : Nontrivial (Fin w) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  have hp : ¬ IsPreprimitive U (Fin w) := by
    intro hp
    rcases Nat.even_or_odd w with he | ho
    · exact heven ⟨w,hwc,by omega,he,U,hp,u,hu⟩
    have h13 : 13 ≤ w := by obtain ⟨k,hk⟩ := ho; omega
    let : Nontrivial U := by
      obtain ⟨a,b,hab⟩ := exists_pair_ne (Fin w)
      obtain ⟨g,hg⟩ := exists_smul_eq U a b
      exact ⟨⟨g,1,fun he => hab (by simpa only [he,one_smul] using hg)⟩⟩
    obtain ⟨M,hM,hm,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
    by_cases hc : IsMulCommutative M
    · exact hodd ⟨w,hwc,h13,ho,U,hp,⟨M,⟨hM,hm,fun {K} hk hne hle => (hmin K hk hle).resolve_left hne⟩,hc⟩,u,hu⟩
    · exact hprim ⟨w,h13,hwc,U,⟨hp,M,hM,hmin,hc⟩,u,hu⟩
  refine ⟨U,u,ht,hwc,hu,fun h => hstrict ⟨w,hwc,U,h,u,hu⟩,hn,ha,hp,?_⟩
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hp x
  exact ⟨B,hB,(wide_original_block_cases_of_mark u hu hw hcut hb hB).resolve_right hq⟩

end Erdos1162

/-- info: 'Erdos1162.wide_nonbinary_mark_after_counted_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.wide_nonbinary_mark_after_counted_rows
