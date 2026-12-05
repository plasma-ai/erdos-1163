module

public import Erdos1162.BinaryDegreeFourPriority
public import Erdos1162.CyclicOrbitDeletion
import all Erdos1162.KleinBlock
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases

/-!
# Orbit recognition for small binary actions

`binary_four_conjugate_or_cyclic` shows that a transitive 2-group on four points is conjugate to the
dihedral block, equal to the Klein block, or cyclic. For a permutation 2-group with no singleton
orbits and no cover by the four even critical orbit types,
`noncritical_binary_has_cyclic_four_or_larger_orbit` gives a cyclic transitive orbit on four points
or an orbit of size at least eight carrying none of those four types.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private theorem four_involution_of_no_fixed_point (g : Perm (Fin 4))
    (hsq : g^2 = 1) (hfixed : ∀ x, g x ≠ x) : g ∈ kleinBlock := by
  have hor : ∀ σ : Perm (Fin 4), σ^2 = 1 → (∀ x, σ x ≠ x) →
      σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2 := by
    decide +kernel
  rcases hor g hsq hfixed with rfl | rfl | rfl
  · exact mem_kleinBlock_of_double_swap (by decide)
  · exact mem_kleinBlock_of_double_swap (by decide)
  · exact mem_kleinBlock_of_double_swap (by decide)

/-- A binary transitive four-point action is dihedral, Klein four, or cyclic.
The dihedral case keeps its actual conjugating relabeling. -/
theorem binary_four_conjugate_or_cyclic (U : Subgroup (Perm (Fin 4)))
    (hU : IsPGroup 2 U) [IsPretransitive U (Fin 4)] :
    (∃ e : Perm (Fin 4), U.map (MulAut.conj e).toMonoidHom = dihedralBlock) ∨
      U = kleinBlock ∨ IsCyclic U := by
  have hle := BinaryNormalF.card_le_eight_of_isPGroup_degree_four U hU
  have hdiv : 4 ∣ Nat.card U := by
    have h := (stabilizer U (0 : Fin 4)).index_dvd_card
    rwa [index_stabilizer_of_transitive U (0 : Fin 4), Nat.card_fin] at h
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hcases : Nat.card U = 4 ∨ Nat.card U = 8 := by omega
  rcases hcases with hcard | hcard
  · by_cases hsq : ∀ g : U, g^2 = 1
    · right
      left
      have hk : U ≤ kleinBlock := by
        intro σ hσ
        by_cases hδ : σ = 1
        · exact hδ ▸ kleinBlock.one_mem
        apply four_involution_of_no_fixed_point σ (congrArg Subtype.val (hsq ⟨σ,hσ⟩))
        intro x hx
        let K := stabilizer U x
        have hi : K.index = 4 := by rw [index_stabilizer_of_transitive U x,Nat.card_fin]
        have hc := K.index_mul_card
        rw [hi,hcard] at hc
        have hk1 : Nat.card K = 1 := by omega
        have hb : K = ⊥ := Subgroup.eq_bot_of_card_eq K hk1
        have hm : (⟨σ,hσ⟩ : U) ∈ K := hx
        have hm' : (⟨σ,hσ⟩ : U) ∈ (⊥ : Subgroup U) := hb ▸ hm
        have hσone : (⟨σ,hσ⟩ : U) = 1 := Subgroup.mem_bot.mp hm'
        exact hδ (congrArg (fun g : U => g.val) hσone)
      exact Subgroup.eq_of_le_of_card_ge hk (by rw [hcard,card_kleinBlock])
    · right
      right
      push Not at hsq
      obtain ⟨g,hg⟩ := hsq
      have hd := orderOf_dvd_natCard g
      rw [hcard] at hd
      have horder : orderOf g = 4 := by
        by_contra hn
        have hd2 : orderOf g ∣ 2 := by
          have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
          interval_cases h : orderOf g <;> simp_all
        exact hg (orderOf_dvd_iff_pow_eq_one.mp hd2)
      exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g,horder.trans hcard.symm⟩
  · left
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hd : Nat.card dihedralBlock = 8 := card_profileOrbitNormalizer (0 : Fin 6)
    let P : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard U (by
      rw [hcard,Nat.card_perm,Nat.card_fin]
      decide +kernel)
    let Q : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard dihedralBlock (by
      rw [hd,Nat.card_perm,Nat.card_fin]
      decide +kernel)
    obtain ⟨e,he⟩ := exists_smul_eq (Perm (Fin 4)) P Q
    exact ⟨e,congrArg Sylow.toSubgroup he⟩

private def binaryOrbitChartMap {n w : ℕ} {H : Subgroup (Perm (Fin n))} {x : Fin n}
    (e : orbit H x ≃ Fin w) : H →* Perm (Fin w) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H (orbit H x))

private theorem binaryOrbitChart_mark {n w : ℕ} {H : Subgroup (Perm (Fin n))} {x : Fin n}
    (e : orbit H x ≃ Fin w) :
    IsPretransitive (binaryOrbitChartMap e).range (Fin w) ∧
      ∃ u : Fin w ↪ Fin n, x ∈ Set.range u ∧ InducesLocalAction H u (binaryOrbitChartMap e).range := by
  let ρ := binaryOrbitChartMap e
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  have h (g : H) (i : Fin w) : g.val (u i) = u (ρ g i) := by
    change g.val (e.symm i).val = (e.symm (e (g • e.symm i))).val
    rw [e.symm_apply_apply]
    rfl
  refine ⟨⟨?_⟩,u,⟨e ⟨x,mem_orbit_self x⟩,?_⟩,?_,?_⟩
  · intro i j
    obtain ⟨g,hg⟩ := exists_smul_eq H (e.symm i) (e.symm j)
    refine ⟨ρ.rangeRestrict g,?_⟩
    change e (g • e.symm i) = j
    rw [hg,e.apply_symm_apply]
  · change (e.symm (e ⟨x,mem_orbit_self x⟩)).val = x
    rw [e.symm_apply_apply]
  · intro g hg
    let k : H := ⟨g,hg⟩
    exact ⟨ρ.rangeRestrict k,h k⟩
  · intro p
    obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective p
    exact ⟨g.val,g.property,h g⟩

/-- A noncritical binary action has a cyclic four-point orbit or a larger
orbit outside the four critical orbit types. -/
theorem noncritical_binary_has_cyclic_four_or_larger_orbit {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : IsNativeNoncriticalBinary H) :
    HasCyclicTransitiveOrbit 4 H ∨ ∃ x : Fin n, 8 ≤ Nat.card (orbit H x) ∧
      ¬ ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
        i.val < 4 ∧ x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group := by
  by_contra! h
  apply hH.2
  intro x
  by_cases hwide : 8 ≤ Nat.card (orbit H x)
  · exact h.2 x hwide
  obtain ⟨k,hk⟩ := hH.1.1.card_orbit x
  have hlt : Nat.card (orbit H x) < 8 := Nat.lt_of_not_ge hwide
  have hklt : k < 3 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hk]
    exact hlt
  obtain ⟨g,hg⟩ := hH.1.2 x
  let p : orbit H x := ⟨x,mem_orbit_self x⟩
  let q : orbit H x := g • p
  have hpq : p ≠ q := fun he => hg (congrArg Subtype.val he).symm
  let : Nontrivial (orbit H x) := ⟨⟨p,q,hpq⟩⟩
  have hcard : Nat.card (orbit H x) = 2 ∨ Nat.card (orbit H x) = 4 := by
    let : Fintype (orbit H x) := Fintype.ofFinite _
    have hpos : 1 < Nat.card (orbit H x) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0,pow_zero] at hk
      exact (Nat.ne_of_gt hpos) hk
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  rcases hcard with hc | hc
  · let e := Finite.equivFinOfCardEq hc
    let U := (binaryOrbitChartMap e).range
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    let : IsPretransitive U (Fin 2) := hU
    have hd : 2 ∣ Nat.card U := by
      have hi := (stabilizer U (0 : Fin 2)).index_dvd_card
      rwa [index_stabilizer_of_transitive U (0 : Fin 2),Nat.card_fin] at hi
    have htop : Nat.card (⊤ : Subgroup (Perm (Fin 2))) = 2 := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_perm,Nat.card_fin]
      decide
    have ht : U = ⊤ := by
      apply Subgroup.eq_of_le_of_card_ge le_top
      rw [htop]
      exact Nat.le_of_dvd Nat.card_pos hd
    refine ⟨2,u,by decide,hu,?_⟩
    change InducesLocalAction H u (⊤ : Subgroup (Perm (Fin 2)))
    exact ht ▸ hmark
  · let e := Finite.equivFinOfCardEq hc
    let U := (binaryOrbitChartMap e).range
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    let : IsPretransitive U (Fin 4) := hU
    have hbinary : IsPGroup 2 U :=
      hH.1.1.of_surjective _ (binaryOrbitChartMap e).rangeRestrict_surjective
    rcases binary_four_conjugate_or_cyclic U hbinary with ⟨d,hd⟩ | hk | hcyclic
    · obtain ⟨_,v,hv,hD⟩ := binaryOrbitChart_mark (e.trans d)
      have heq : (binaryOrbitChartMap (e.trans d)).range = dihedralBlock := by
        change ((MulAut.conj d).toMonoidHom.comp (binaryOrbitChartMap e)).range = _
        rwa [MonoidHom.range_comp]
      refine ⟨0,v,by decide,hv,?_⟩
      change InducesLocalAction H v dihedralBlock
      exact heq ▸ hD
    · refine ⟨1,u,by decide,hu,?_⟩
      change InducesLocalAction H u kleinBlock
      exact hk ▸ hmark
    · exact False.elim (h.1 ⟨U,⟨hU,hcyclic⟩,u,hmark⟩)

end Erdos1162

/-- info: 'Erdos1162.binary_four_conjugate_or_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.binary_four_conjugate_or_cyclic

/-- info: 'Erdos1162.noncritical_binary_has_cyclic_four_or_larger_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.noncritical_binary_has_cyclic_four_or_larger_orbit
