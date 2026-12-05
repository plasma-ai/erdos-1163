module

public import Erdos1162.EvenNativeFrontierPredicates
public import Erdos1162.QuartetOrbitRecognition
public import Erdos1162.TransitiveConstituent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.IntervalCases

/-!
# Classification of orbits with at most four points

Every permutation group on at most two labels is a `2`-group, a transitive group on three labels is
`A_3` or `S_3`, and a transitive group on four labels that is not a `2`-group is `A_4` or `S_4`. So
every orbit of at most four points carries a `2`-group, a cyclic or full action on three points, or
an alternating or full action on four points, both as a marked local action
(`small_orbit_marked_classification`) and in the orbit-factor labels
(`small_orbit_factor_classification`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private theorem literal_degree_dvd_card {w : ℕ} (U : Subgroup (Perm (Fin w)))
    [IsPretransitive U (Fin w)] (x : Fin w) : w ∣ Nat.card U := by
  have hd := (stabilizer U x).index_dvd_card
  rwa [index_stabilizer_of_transitive, Nat.card_fin] at hd

/-- Any permutation subgroup on at most two labels is a binary group. -/
theorem binary_of_degree_le_two {w : ℕ} (U : Subgroup (Perm (Fin w))) (hw : w ≤ 2) :
    IsPGroup 2 U := by
  have h := U.card_subgroup_dvd_card
  rw [Nat.card_perm, Nat.card_fin] at h
  have hle : Nat.card U ≤ 2 :=
    (Nat.le_of_dvd (Nat.factorial_pos w) h).trans (Nat.factorial_le hw)
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hcases : Nat.card U = 1 ∨ Nat.card U = 2 := by omega
  rcases hcases with hU | hU
  · exact IsPGroup.of_card (n := 0) hU
  · exact IsPGroup.of_card (n := 1) hU

/-- The two transitive actions on three labels are literally the alternating
group and the full symmetric group. -/
theorem threePoint_eq_alternating_or_top (U : Subgroup (Perm (Fin 3)))
    [IsPretransitive U (Fin 3)] : U = alternatingGroup (Fin 3) ∨ U = ⊤ := by
  by_cases htop : U = ⊤
  · exact Or.inr htop
  left
  have hperm : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm,Nat.card_fin]
    decide
  have hdiv : Nat.card U ∣ 6 := hperm ▸ U.card_subgroup_dvd_card
  have hle : Nat.card U ≤ 6 := Nat.le_of_dvd (by decide) hdiv
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hne6 : Nat.card U ≠ 6 := fun h =>
    htop (Subgroup.eq_top_of_card_eq U (h.trans hperm.symm))
  obtain ⟨k,hk⟩ := literal_degree_dvd_card U (0 : Fin 3)
  have hcard : Nat.card U = 3 := by omega
  apply Perm.eq_alternatingGroup_of_index_eq_two
  have h := U.card_mul_index
  rw [hcard,hperm] at h
  omega

/-- A transitive four-point group that is not a 2-group is the alternating
group or the full symmetric group on the given labels. -/
theorem eq_alternatingGroup_or_top_of_not_isPGroup_two (U : Subgroup (Perm (Fin 4)))
    [IsPretransitive U (Fin 4)] (hU : ¬ IsPGroup 2 U) :
    U = alternatingGroup (Fin 4) ∨ U = ⊤ := by
  by_cases htop : U = ⊤
  · exact Or.inr htop
  left
  have hindex := U.card_mul_index
  rw [Nat.card_perm, Nat.card_fin] at hindex
  change Nat.card U * U.index = 24 at hindex
  have hlow := U.one_lt_index_of_ne_top htop
  apply Perm.eq_alternatingGroup_of_index_eq_two
  by_contra! h
  have hlarge : 3 ≤ U.index := by omega
  have hbound := Nat.mul_le_mul_left (Nat.card U) hlarge
  rw [hindex] at hbound
  obtain ⟨k, hk⟩ := literal_degree_dvd_card U (0 : Fin 4)
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hcases : k = 1 ∨ k = 2 := by omega
  apply hU
  apply IsPGroup.of_card_dvd_pow (n := 3)
  rcases hcases with rfl | rfl
  · rw [hk]
    decide +kernel
  · rw [hk]
    decide +kernel

/-- The subgroup induces the literal local group on the exact support of
the given orbit. -/
def InducesLocalActionOnOrbit {n w : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ u : Fin w ↪ Fin n, Set.range u = orbit H x ∧ InducesLocalAction H u U

/-- Relabelling the points of the orbit produces its literal marked action. -/
theorem induced_labelled_action_on_orbit {n w : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (e : orbit H x ≃ Fin w) : InducesLocalActionOnOrbit H x (numberedGroup H e) := by
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  refine ⟨u,?_,induced_labelled_actual_orbit H x e⟩
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    exact (e.symm j).property
  · intro hy
    refine ⟨e ⟨y,hy⟩,?_⟩
    change (e.symm (e ⟨y,hy⟩)).val = y
    rw [Equiv.symm_apply_apply]

/-- Each physical orbit of size at most four has a binary, cyclic
three-point, symmetric three-point, alternating four-point or symmetric
four-point literal action. -/
theorem small_orbit_marked_classification {n : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (hw : Nat.card (orbit H x) ≤ 4) :
    (∃ w ≤ 4, ∃ U : Subgroup (Perm (Fin w)), IsPGroup 2 U ∧ InducesLocalActionOnOrbit H x U) ∨
    InducesLocalActionOnOrbit H x (alternatingGroup (Fin 3)) ∨
    InducesLocalActionOnOrbit H x (⊤ : Subgroup (Perm (Fin 3))) ∨
    InducesLocalActionOnOrbit H x (alternatingGroup (Fin 4)) ∨
    InducesLocalActionOnOrbit H x (⊤ : Subgroup (Perm (Fin 4))) := by
  rcases (show Nat.card (orbit H x) ≤ 2 ∨ Nat.card (orbit H x) = 3 ∨
    Nat.card (orbit H x) = 4 by omega) with h | h | h
  · let e := Finite.equivFin (orbit H x)
    let U := numberedGroup H e
    exact Or.inl ⟨_,hw,U,binary_of_degree_le_two U h,induced_labelled_action_on_orbit H x e⟩
  · let e := Finite.equivFinOfCardEq h
    let U := numberedGroup H e
    let : IsPretransitive U (Fin 3) := inferInstance
    have hu : InducesLocalActionOnOrbit H x U := induced_labelled_action_on_orbit H x e
    rcases threePoint_eq_alternating_or_top U with hA | hS
    · exact Or.inr (Or.inl (hA ▸ hu))
    · exact Or.inr (Or.inr (Or.inl (hS ▸ hu)))
  · let e := Finite.equivFinOfCardEq h
    let U := numberedGroup H e
    let : IsPretransitive U (Fin 4) := inferInstance
    have hu : InducesLocalActionOnOrbit H x U := induced_labelled_action_on_orbit H x e
    by_cases hb : IsPGroup 2 U
    · exact Or.inl ⟨4,le_rfl,U,hb,hu⟩
    rcases eq_alternatingGroup_or_top_of_not_isPGroup_two U hb with hA | hS
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hA ▸ hu))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hS ▸ hu))))

/-- A full symmetric action on a marked four-point orbit. -/
def HasNaturalSymmetricFourAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ u : Fin 4 ↪ Fin n, InducesLocalAction H u (⊤ : Subgroup (Perm (Fin 4)))

private theorem induced_labelled_index_orbit {n w : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) (e : o.orbit ≃ Fin w) :
    ∃ u : Fin w ↪ Fin n, Set.range u = o.orbit ∧
      InducesLocalAction H u (numberedGroup H e) := by
  revert e
  refine Quotient.ind' (fun x e => ?_) o
  exact induced_labelled_action_on_orbit H x e

private theorem cyclic_three_labelled_image_eq_alternating
    (e : Multiplicative (ZMod 3) ≃ Fin 3) :
    numberedGroup (Multiplicative (ZMod 3)) e = alternatingGroup (Fin 3) := by
  let T := Multiplicative (ZMod 3)
  let U := numberedGroup T e
  let : IsPretransitive U (Fin 3) := inferInstance
  rcases threePoint_eq_alternating_or_top U with hA | hS
  · exact hA
  · exfalso
    have hcard : Nat.card U = 3 :=
      (card_numberedGroup (G := T) (e := e)).trans
        ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3))
    rw [hS, Subgroup.card_top, Nat.card_perm, Nat.card_fin] at hcard
    contradiction

/-- The small orbit classification in the original orbit-factor labels.
Cyclic triples carry the regular cubic action and alternating quadruples
carry the literal natural action. -/
theorem small_orbit_factor_classification {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) (hw : Nat.card o.orbit ≤ 4) :
    IsPGroup 2 (transitiveConstituent H o) ∨
    IsFullThreePointOrbit o ∨
    (∃ e : Multiplicative (ZMod 3) ≃ o.orbit,
      (MulAction.toPermHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).range.map
        e.permCongrHom.toMonoidHom = transitiveConstituent H o) ∨
    (∃ e : Fin 4 ≃ o.orbit,
      (alternatingGroup (Fin 4)).map e.permCongrHom.toMonoidHom = transitiveConstituent H o) ∨
    (∃ u : Fin 4 ↪ Fin n, Set.range u = o.orbit ∧
      InducesLocalAction H u (⊤ : Subgroup (Perm (Fin 4)))) := by
  rcases (show Nat.card o.orbit ≤ 2 ∨ Nat.card o.orbit = 3 ∨ Nat.card o.orbit = 4
    by omega) with h | h | h
  · let e := Finite.equivFin o.orbit
    let U := numberedGroup H e
    have hU : IsPGroup 2 U := binary_of_degree_le_two U h
    have hback : U.map e.symm.permCongrHom.toMonoidHom = transitiveConstituent H o :=
      map_numberedGroup
    exact Or.inl (hback ▸ hU.map e.symm.permCongrHom.toMonoidHom)
  · let e := Finite.equivFinOfCardEq h
    let U := numberedGroup H e
    let : IsPretransitive U (Fin 3) := inferInstance
    have hback : U.map e.symm.permCongrHom.toMonoidHom = transitiveConstituent H o :=
      map_numberedGroup
    rcases threePoint_eq_alternating_or_top U with hA | hS
    · let c : Multiplicative (ZMod 3) ≃ Fin 3 := Finite.equivFinOfCardEq
        ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3))
      refine Or.inr (Or.inr (Or.inl ⟨c.trans e.symm,?_⟩))
      change (MulAction.toPermHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).range.map
        (e.symm.permCongrHom.toMonoidHom.comp c.permCongrHom.toMonoidHom) =
        transitiveConstituent H o
      rw [← Subgroup.map_map, ← MonoidHom.range_comp]
      change (numberedGroup (Multiplicative (ZMod 3)) c).map
        e.symm.permCongrHom.toMonoidHom = transitiveConstituent H o
      rw [cyclic_three_labelled_image_eq_alternating, ← hA, hback]
    · rw [hS, Subgroup.map_top_of_surjective _ e.symm.permCongrHom.surjective] at hback
      exact Or.inr (Or.inl ⟨h,hback.symm⟩)
  · let e := Finite.equivFinOfCardEq h
    let U := numberedGroup H e
    let : IsPretransitive U (Fin 4) := inferInstance
    have hback : U.map e.symm.permCongrHom.toMonoidHom = transitiveConstituent H o :=
      map_numberedGroup
    by_cases hb : IsPGroup 2 U
    · exact Or.inl (hback ▸ hb.map e.symm.permCongrHom.toMonoidHom)
    rcases eq_alternatingGroup_or_top_of_not_isPGroup_two U hb with hA | hS
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm,hA ▸ hback⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hS ▸ induced_labelled_index_orbit H o e))))

/-- info: 'Erdos1162.small_orbit_factor_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_orbit_factor_classification

/-- info: 'Erdos1162.eq_alternatingGroup_or_top_of_not_isPGroup_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_alternatingGroup_or_top_of_not_isPGroup_two

/-- info: 'Erdos1162.small_orbit_marked_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_orbit_marked_classification

end Erdos1162
