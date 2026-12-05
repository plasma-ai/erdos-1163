module

public import Erdos1162.TwoQuartetOrbit
public import Erdos1162.EvenTwoLabelComparator
import all Erdos1162.OddComparatorFrontier
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Two-label comparator for graph-kernel two-quartet actions

A group acting faithfully and transitively on four points with order divisible by three has four
Sylow `3`-subgroups and acts faithfully on them (`faithful_four_point_sylow_three_action`). For a
transitive `U ≤ S_8` with two minimal blocks of four points on which the block stabilizer acts
faithfully, with component order divisible by three, this action and the block exchange give a
faithful action on six labels, so `HasTwoLabelComparator U`. Such graph-kernel orbits satisfy the
even and odd polynomial forward bounds (`graph_two_quartet_even_polynomial`,
`graph_two_quartet_odd_polynomial`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

section FourPointAction

variable {K : Type*} [Group K] [Finite K] [MulAction K (Fin 4)] [FaithfulSMul K (Fin 4)]

private theorem four_point_sylow_three_card_le : Nat.card (Sylow 3 K) ≤ 4 := by
  let f := MulAction.toPermHom K (Fin 4)
  have hf : Function.Injective f := MulAction.toPerm_injective
  have hd₀ : Nat.card K ∣ 24 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
    have hd := f.range.card_subgroup_dvd_card
    rw [Nat.card_perm, Nat.card_fin] at hd
    exact hd
  let P : Sylow 3 K := Classical.choice inferInstance
  have hd : Nat.card (Sylow 3 K) ∣ 24 := P.card_dvd_index.trans (P.toSubgroup.index_dvd_card.trans hd₀)
  have hn := Nat.le_of_dvd (by decide : 0 < 24) hd
  have hm := card_sylow_modEq_one 3 K
  interval_cases h : Nat.card (Sylow 3 K) <;> norm_num [h, Nat.ModEq] at *

private theorem four_point_sylow_three_fixed_card (h₃ : 3 ∣ Nat.card K) (P : Sylow 3 K) :
    Nat.card (MulAction.fixedPoints P (Fin 4)) = 1 := by
  have hd := P.dvd_card_of_dvd_card h₃
  obtain ⟨t, ht⟩ : ∃ t : P, t ≠ 1 := by
    by_contra! hall
    let : Unique P := ⟨⟨1⟩, hall⟩
    simp at hd
  obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ MulAction.fixedPoints P (Fin 4) := by
    by_contra! h
    apply ht
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := Fin 4)
    intro x
    have hfix : ∀ g : P, g • x = x := h x
    change t.val • x = (1 : K) • x
    rw [one_smul]
    exact hfix t
  have hlt : Nat.card (MulAction.fixedPoints P (Fin 4)) < 4 := by
    simpa only [Nat.card_fin] using Finite.card_subtype_lt hx
  have hm := P.isPGroup'.card_modEq_card_fixedPoints (Fin 4)
  simp only [Nat.card_fin, Nat.ModEq] at hm
  omega

omit [Finite K] [FaithfulSMul K (Fin 4)] in
private theorem smul_fixed_point_sylow_three (g : K) (P : Sylow 3 K) {x : Fin 4}
    (hx : x ∈ MulAction.fixedPoints P (Fin 4)) :
    g • x ∈ MulAction.fixedPoints (g • P : Sylow 3 K) (Fin 4) := by
  intro h
  let t : K := h.val
  have hm : t ∈ (g • P : Sylow 3 K).toSubgroup := h.property
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hm
  obtain ⟨a, ha, he⟩ := hm
  change g * a * g⁻¹ = t at he
  have hax : a • x = x := (show ∀ p : P, p • x = x from hx) ⟨a, ha⟩
  change t • (g • x) = g • x
  rw [← he, mul_smul, mul_smul, inv_smul_smul, hax]

/-- The four points of a faithful transitive action are the unique fixed
points of its Sylow-three subgroups whenever three divides its order. -/
theorem faithful_four_point_sylow_three_action [IsPretransitive K (Fin 4)]
    (h₃ : 3 ∣ Nat.card K) : Nat.card (Sylow 3 K) = 4 ∧ FaithfulSMul K (Sylow 3 K) := by
  classical
  choose p hp using fun P : Sylow 3 K =>
    Nat.card_eq_one_iff_exists.mp (four_point_sylow_three_fixed_card h₃ P)
  have he (g : K) (P : Sylow 3 K) : (p (g • P)).val = g • (p P).val := by
    have h := hp (g • P) ⟨g • (p P).val, smul_fixed_point_sylow_three g P (p P).property⟩
    exact (congrArg Subtype.val h).symm
  let P₀ : Sylow 3 K := Classical.choice inferInstance
  have hs : Function.Surjective (fun P : Sylow 3 K => (p P).val) := by
    intro x
    obtain ⟨g, hg⟩ := exists_smul_eq K (p P₀).val x
    exact ⟨g • P₀, (he g P₀).trans hg⟩
  have h₄ : 4 ≤ Nat.card (Sylow 3 K) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective _ hs
  refine ⟨le_antisymm four_point_sylow_three_card_le h₄, ⟨?_⟩⟩
  intro a b hab
  apply eq_of_smul_eq_smul (α := Fin 4)
  intro x
  obtain ⟨P, rfl⟩ := hs x
  rw [← he a P, ← he b P, hab P]

end FourPointAction

/-- Conjugation on the Sylow-three subgroups and the block exchange
give a faithful product action. -/
theorem graph_kernel_product_embedding {U : Type*} [Group U] [Finite U]
    (χ : U →* Perm (Fin 2)) [MulAction χ.ker (Fin 4)] [FaithfulSMul χ.ker (Fin 4)]
    [IsPretransitive χ.ker (Fin 4)] (h₃ : 3 ∣ Nat.card χ.ker) :
    ∃ f : U →* Perm (Fin 4) × Perm (Fin 2), Function.Injective f := by
  obtain ⟨hc, hf⟩ := faithful_four_point_sylow_three_action h₃
  let : FaithfulSMul χ.ker (Sylow 3 χ.ker) := hf
  let e : Sylow 3 χ.ker ≃ Fin 4 := Finite.equivFinOfCardEq hc
  let ρ : U →* Perm (Sylow 3 χ.ker) :=
    (MulAction.toPermHom (MulAut χ.ker) (Sylow 3 χ.ker)).comp MulAut.conjNormal
  let p : U →* Perm (Fin 4) := e.permCongrHom.toMonoidHom.comp ρ
  let f := p.prod χ
  refine ⟨f, f.ker_eq_bot_iff.mp ?_⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have he : (p g, χ g) = (1, 1) := hg
  have hker : g ∈ χ.ker := congrArg (fun z : Perm (Fin 4) × Perm (Fin 2) => z.2) he
  let k : χ.ker := ⟨g, hker⟩
  have hρ : ρ g = 1 := by
    have h := congrArg (fun z : Perm (Fin 4) × Perm (Fin 2) => z.1) he
    change e.permCongrHom (ρ g) = 1 at h
    exact e.permCongrHom.injective (h.trans (map_one e.permCongrHom).symm)
  have hk : k = 1 := by
    apply eq_of_smul_eq_smul (α := Sylow 3 χ.ker)
    intro P
    rw [one_smul, Sylow.smul_def, ← MulAut.conjNormal_val (h := k)]
    exact Equiv.congr_fun hρ P
  exact congrArg Subtype.val hk

/-- The disjoint four-point and two-point permutation actions are
faithful on their six original comparator labels. -/
def fourTwoProductAction : Perm (Fin 4) × Perm (Fin 2) →* Perm (Fin 6) :=
  (finSumFinEquiv (m := 4) (n := 2)).permCongrHom.toMonoidHom.comp
    (Perm.sumCongrHom (Fin 4) (Fin 2))

theorem fourTwoProductAction_injective : Function.Injective fourTwoProductAction :=
  (finSumFinEquiv (m := 4) (n := 2)).permCongrHom.injective.comp Perm.sumCongrHom_injective

section LiteralChart

variable (U : Subgroup (Perm (Fin 8))) (B : Set (Fin 8))

/-- The actual permutation of the two original quartet blocks. -/
noncomputable def twoQuartetBlockExchange (hblocks : Nat.card (blockSystem U B) = 2) :
    U →* Perm (Fin 2) :=
  (Finite.equivFinOfCardEq hblocks).permCongrHom.toMonoidHom.comp (toPermHom U (blockSystem U B))

theorem twoQuartetBlockExchange_ker_eq_stabilizer (hblocks : Nat.card (blockSystem U B) = 2) :
    (twoQuartetBlockExchange U B hblocks).ker = stabilizer U B := by
  let e := Finite.equivFinOfCardEq hblocks
  have hfix : ∀ (p : Perm (Fin 2)) (i : Fin 2), p i = i → p = 1 := by decide +kernel
  ext g
  constructor
  · intro hg
    have h := congrArg (fun p : Perm (Fin 2) => p (e (blockSystem.baseBlock U B)))
      (MonoidHom.mem_ker.mp hg)
    apply mem_stabilizer_iff.mpr
    have hbase : g • blockSystem.baseBlock U B = blockSystem.baseBlock U B := by
      apply e.injective
      simpa [twoQuartetBlockExchange,e] using h
    exact congrArg Subtype.val hbase
  · intro hg
    apply MonoidHom.mem_ker.mpr
    apply hfix _ (e (blockSystem.baseBlock U B))
    have h : g • blockSystem.baseBlock U B = blockSystem.baseBlock U B :=
      Subtype.ext (mem_stabilizer_iff.mp hg)
    simpa [twoQuartetBlockExchange,e] using congrArg e h

/-- The kernel of block exchange acts on the actual first quartet. -/
noncomputable def twoQuartetGraphCoordinate
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2) :
    (twoQuartetBlockExchange U B hblocks).ker →* Perm (Fin 4) :=
  (Finite.equivFinOfCardEq hsize).permCongrHom.toMonoidHom.comp
    ((MulAction.toPermHom (stabilizer U B) B).comp
      (Subgroup.inclusion (twoQuartetBlockExchange_ker_eq_stabilizer U B hblocks).le))

variable [IsPretransitive U (Fin 8)] {B} {x : Fin 8} (hB : IsMinimalBlock U x B)
include hB

/-- If the block-preserving kernel is faithful on one actual quartet,
conjugation on its four Sylow-three subgroups and the block exchange give
a faithful six-label action of the original group. -/
theorem two_quartet_graph_has_faithful_six_label_action
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)
    (hfaith : Function.Injective (MulAction.toPermHom (stabilizer U B) B))
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B)) :
    ∃ f : U →* Perm (Fin 6), Function.Injective f := by
  let χ := twoQuartetBlockExchange U B hblocks
  let p := twoQuartetGraphCoordinate U B hsize hblocks
  let e := Finite.equivFinOfCardEq hsize
  have hk : χ.ker = stabilizer U B :=
    twoQuartetBlockExchange_ker_eq_stabilizer U B hblocks
  have hp : Function.Injective p := e.permCongrHom.injective.comp
    (hfaith.comp (Subgroup.inclusion_injective hk.le))
  let : MulAction χ.ker (Fin 4) := MulAction.compHom (Fin 4) p
  let : FaithfulSMul χ.ker (Fin 4) := ⟨fun {a b} h => hp (Equiv.ext h)⟩
  let : IsPretransitive (stabilizer U B) B := isPretransitive_stabilizer_of_isBlock hB.isBlock
  let : IsPretransitive χ.ker (Fin 4) := by
    constructor
    intro i j
    obtain ⟨g,hg⟩ := exists_smul_eq (stabilizer U B) (e.symm i) (e.symm j)
    refine ⟨⟨g.val,hk.symm ▸ g.property⟩,?_⟩
    change e (g • e.symm i) = j
    rw [hg,e.apply_symm_apply]
  have h3 : 3 ∣ Nat.card χ.ker := by
    rw [hk]
    exact hthree.trans (Subgroup.card_dvd_of_surjective
      (f := toInducedGroup (stabilizer U B) B) toInducedGroup_surjective)
  obtain ⟨f,hf⟩ := graph_kernel_product_embedding χ h3
  exact ⟨fourTwoProductAction.comp f,fourTwoProductAction_injective.comp hf⟩

/-- A graph-kernel action yields the literal comparison on two fewer labels
used by the native forward estimates in both parities. -/
theorem two_quartet_graph_hasTwoLabelComparator
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)
    (hfaith : Function.Injective (MulAction.toPermHom (stabilizer U B) B))
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B)) : HasTwoLabelComparator U := by
  obtain ⟨f,hf⟩ := two_quartet_graph_has_faithful_six_label_action U hB hsize hblocks hfaith hthree
  refine ⟨6,by decide,f.range,1,0,fun b J => ?_⟩
  simpa only [pow_zero,mul_one,one_mul] using
    (orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)).le

end LiteralChart

/-- A nonbinary two-quartet chart whose block-preserving kernel is
faithful on its first original quartet. -/
def HasGraphTwoQuartetLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ ht : IsPretransitive U (Fin 8), letI := ht
    ∃ (x : Fin 8) (B : Set (Fin 8)), IsMinimalBlock U x B ∧
      Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 2 ∧ 3 ∣ Nat.card (inducedGroup (stabilizer U B) B) ∧
        Function.Injective (MulAction.toPermHom (stabilizer U B) B)

/-- A marked graph-kernel two-quartet orbit on its original eight labels. -/
def HasGraphTwoQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, HasGraphTwoQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

private theorem hasBoundedTwoLabelComparator_of_hasGraphTwoQuartetOrbit {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (h : HasGraphTwoQuartetOrbit H) :
    HasBoundedTwoLabelComparator 9 H := by
  obtain ⟨U,⟨ht,x,B,hB,hsize,hblocks,hthree,hfaith⟩,u,hu⟩ := h
  let := ht
  exact ⟨8,U,two_quartet_graph_hasTwoLabelComparator U hB hsize hblocks hfaith hthree,u,hu⟩

/-- Graph-kernel two-quartet actions satisfy the even forward bounds. -/
theorem graph_two_quartet_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasGraphTwoQuartetOrbit H) :=
  (even_bounded_two_label_comparator_polynomial 9).mono
    (fun _ _ => hasBoundedTwoLabelComparator_of_hasGraphTwoQuartetOrbit)

/-- Graph-kernel two-quartet actions satisfy the odd forward bounds. -/
theorem graph_two_quartet_odd_polynomial :
    OddFamilyPolynomialForwardBound (fun _ H => HasGraphTwoQuartetOrbit H) :=
  (odd_bounded_two_label_comparator_polynomial 9).mono
    (fun _ _ => hasBoundedTwoLabelComparator_of_hasGraphTwoQuartetOrbit)

/-- info: 'Erdos1162.graph_two_quartet_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graph_two_quartet_even_polynomial

/-- info: 'Erdos1162.graph_two_quartet_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graph_two_quartet_odd_polynomial

/-- info: 'Erdos1162.two_quartet_graph_hasTwoLabelComparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_graph_hasTwoLabelComparator

end Erdos1162
