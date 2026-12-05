module

public import Erdos1163.SylowNormalizerTransitivity
public import Erdos1163.PrimeCycleCentralizer
import Erdos1163.SimpleQuotientLift
import Erdos1162.BochertMotion
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.MaximalSubgroups
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Normalizer motion bound on fixed points of prime-order elements

Let `g` have prime order `p`, with `q` nontrivial cycles and `f` fixed points in a primitive group
`G ≤ Perm X` omitting `Alt(X)`. If `5 ≤ f` and `q + 2 ≤ f < p`, the image of the normalizer of `⟨g⟩`
on the fixed points omits their alternating group (`not_alternating_le_fixedPoints_normalizer`). If
`G` is doubly transitive, `⟨g⟩` is Sylow, `f < p` and some normalizer element moves between one and
`2*q` fixed points, then `f ≤ 20*q` (`fixedPoints_card_le_twenty_mul_of_normalizer_motion`).
-/

@[expose] public section

open Equiv Equiv.Perm MulAction Subgroup
open scoped Classical

namespace Erdos1163

private theorem mem_fixedPoints_zpowers_iff {G X : Type*} [Group G] [MulAction G X]
    (g : G) (x : X) : x ∈ fixedPoints (zpowers g) X ↔ g • x = x := by
  constructor
  · intro h
    exact h ⟨g, mem_zpowers g⟩
  · intro h a
    obtain ⟨j, hj⟩ := a.property
    change (a : G) • x = x
    rw [← hj]
    exact mem_fixedBy_zpow h j

theorem normalizerFixedPoints_zpowers_eq {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (g : G) :
    (normalizerFixedPoints (X := X) (zpowers g) : Set X) = (↑(g.val.supportᶜ) : Set X) := by
  ext x
  change x ∈ fixedPoints (zpowers g) X ↔ x ∈ g.val.supportᶜ
  rw [mem_fixedPoints_zpowers_iff]
  simp only [Finset.mem_compl, Perm.mem_support, not_not]
  rfl

/-- The complement of the fixed points of a cyclic group is the support
of its generator. -/
theorem card_normalizer_nonfixed_eq_support {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (g : G) :
    Nat.card ((normalizerFixedPoints (X := X) (zpowers g))ᶜ :
      SubMulAction (normalizer (zpowers g : Set G)) X) = g.val.support.card := by
  let F := normalizerFixedPoints (X := X) (zpowers g)
  change Nat.card ((F : Set X)ᶜ : Set X) = _
  rw [normalizerFixedPoints_zpowers_eq, ← Finset.coe_compl, compl_compl,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The normalizer fixed-set action has the same degree as the number of
points fixed by a cyclic generator. -/
theorem card_normalizer_fixed_eq_compl_support {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (g : G) :
    Nat.card (normalizerFixedPoints (X := X) (zpowers g)) = g.val.supportᶜ.card := by
  change Nat.card (normalizerFixedPoints (X := X) (zpowers g) : Set X) = _
  rw [normalizerFixedPoints_zpowers_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The action on fixed points of the normalizer of a cyclic prime-order
subgroup cannot contain their alternating group when the number of fixed
points is greater than the number of cycles plus one and less than the prime. -/
theorem not_alternating_le_fixedPoints_normalizer {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (hprim : IsPreprimitive G X) (hAlt : ¬ alternatingGroup X ≤ G)
    (g : G) {p q : ℕ} [Fact p.Prime] (hg : orderOf g = p)
    (hy : Nat.card ((normalizerFixedPoints (X := X) (zpowers g))ᶜ :
      SubMulAction (normalizer (zpowers g : Set G)) X) = p * q)
    (hfive : 5 ≤ Nat.card (normalizerFixedPoints (X := X) (zpowers g)))
    (hbig : q + 2 ≤ Nat.card (normalizerFixedPoints (X := X) (zpowers g)))
    (hsmall : Nat.card (normalizerFixedPoints (X := X) (zpowers g)) < p) :
    ¬ alternatingGroup (normalizerFixedPoints (X := X) (zpowers g)) ≤
      (toPermHom (normalizer (zpowers g : Set G)) (normalizerFixedPoints (X := X) (zpowers g))).range := by
  intro hcontains
  let P := zpowers g
  let N := normalizer (P : Set G)
  let F := normalizerFixedPoints (X := X) P
  let Y := Fᶜ
  let ρF := toPermHom N F
  let ρY := toPermHom N Y
  let gn : N := ⟨g, le_normalizer (mem_zpowers g)⟩
  let A := alternatingGroup F
  let J := A.comap ρF
  let f : J →* A := (ρF.comp J.subtype).codRestrict A (fun j => j.property)
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨n, hn⟩ := hcontains a.property
    have hmem : n ∈ J := by
      change ρF n ∈ A
      rw [show ρF n = a.val from hn]
      exact a.property
    exact ⟨⟨n, hmem⟩, Subtype.ext hn⟩
  let H := commutator J
  let ff := f.comp H.subtype
  have hff : Function.Surjective ff := by
    intro a
    have hmap : H.map f = ⊤ := (map_commutator_of_surjective hf).trans
      (commutator_alternatingGroup_eq_top hfive)
    have ha : a ∈ H.map f := hmap ▸ mem_top a
    obtain ⟨j, hj, rfl⟩ := ha
    exact ⟨⟨j, hj⟩, rfl⟩
  let e := IsCyclic.mulAutMulEquiv P
  let _ : CommGroup (MulAut P) := e.toMonoidHom.commGroupOfInjective e.injective
  let conj := P.normalizerMonoidHom.comp J.subtype
  have hker : H ≤ conj.ker := by
    change _root_.commutator J ≤ conj.ker
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  let σg := ρY gn
  let C := centralizer ({σg} : Set (Perm Y))
  let jh : H →* N := J.subtype.comp H.subtype
  let r : H →* C := (ρY.comp jh).codRestrict C (fun h => by
    have hc := hker h.property
    rw [show conj.ker = P.normalizerMonoidHom.ker.comap J.subtype from rfl,
      P.normalizerMonoidHom_ker] at hc
    have hl : Commute (jh h : G) g := by
      exact (Subgroup.mem_centralizer_iff.mp hc g (mem_zpowers g)).symm
    have hn : Commute (jh h) gn := by
      exact Subtype.ext hl
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hn.map ρY).eq)
  have hpow : σg ^ p = 1 := by
    have hgn : gn ^ p = 1 := Subtype.ext (hg ▸ pow_orderOf_eq_one g)
    rw [← map_pow, hgn, map_one]
  have hsupp : σg.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Perm.mem_support]
    intro he
    have hx : (x : X) ∉ fixedPoints P X := x.property
    exact hx ((mem_fixedPoints_zpowers_iff g x.val).2 (congrArg Subtype.val he))
  have hnd : ¬ Nat.card A ∣ Nat.card C :=
    not_dvd_card_centralizer_of_fixed_free_prime_power σg hpow hsupp hy hfive hbig hsmall
  let _ : IsSimpleGroup A := alternatingGroup.isSimpleGroup hfive
  obtain ⟨σ, _, hσ⟩ := Perm.exists_mem_stabilizer_isThreeCycle_of_two_lt_ncard
    (s := (Set.univ : Set F)) (by rw [Set.ncard_univ]; exact (by decide : 2 < 5).trans_le hfive)
  let σA : A := ⟨σ, hσ.sign⟩
  obtain ⟨z, hz⟩ := surjective_comp_ker_subtype_of_not_dvd_card ff r hff hnd σA
  let x := jh z.val
  have hxF : ρF x = σ := congrArg Subtype.val hz
  have hxY : ρY x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp z.property)
  have he : x.val.val = Perm.ofSubtype σ := by
    ext a
    by_cases ha : a ∈ F
    · rw [Perm.ofSubtype_apply_of_mem _ ha]
      exact congrArg Subtype.val (DFunLike.congr_fun hxF ⟨a, ha⟩)
    · rw [Perm.ofSubtype_apply_of_not_mem _ ha]
      exact congrArg Subtype.val (DFunLike.congr_fun hxY (⟨a, ha⟩ : Y))
  have hthree : (Perm.ofSubtype σ).IsThreeCycle := by
    rw [← card_support_eq_three_iff, Perm.support_ofSubtype, Finset.card_map]
    exact hσ.card_support
  exact hAlt (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hthree
    (he ▸ x.val.property))

/-- In the doubly transitive case, one normalizer element moving at most
twice the number of prime cycles bounds the whole fixed-point set. -/
theorem fixedPoints_card_le_twenty_mul_of_normalizer_motion {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (htwo : IsMultiplyPretransitive G X 2) (hAlt : ¬ alternatingGroup X ≤ G)
    (g : G) {p q : ℕ} [Fact p.Prime] (hg : orderOf g = p) (hq : 0 < q)
    (P : Sylow p G) (hP : (P : Subgroup G) = zpowers g) :
    let N := normalizer (zpowers g : Set G)
    let F := normalizerFixedPoints (X := X) (zpowers g)
    Nat.card (Fᶜ : SubMulAction N X) = p * q → Nat.card F < p →
    (∃ n : N, toPermHom N F n ≠ 1 ∧ (toPermHom N F n).support.card ≤ 2 * q) →
    Nat.card F ≤ 20 * q := by
  dsimp only
  intro hy hsmall hmotion
  let N := normalizer (zpowers g : Set G)
  let F := normalizerFixedPoints (X := X) (zpowers g)
  let ρ := toPermHom N F
  by_contra! hlarge
  have hf : 20 * q < Nat.card F := hlarge
  have hnot : ¬ alternatingGroup F ≤ ρ.range :=
    not_alternating_le_fixedPoints_normalizer (isPreprimitive_of_is_two_pretransitive htwo)
      hAlt g hg hy (by omega) (by omega) hsmall
  have hN : IsMultiplyPretransitive N F 2 := by
    have ht := sylow_normalizer_isMultiplyPretransitive_fixedPoints P htwo
    change IsMultiplyPretransitive (normalizer ((P : Subgroup G) : Set G))
      (normalizerFixedPoints (X := X) (P : Subgroup G)) 2 at ht
    rw [hP] at ht
    exact ht
  have hρ : IsMultiplyPretransitive ρ.range F 2 := by
    apply isMultiplyPretransitive_iff.mpr
    intro a b
    obtain ⟨n, hn⟩ := isMultiplyPretransitive_iff.mp hN a b
    exact ⟨⟨ρ n, ⟨n, rfl⟩⟩, hn⟩
  obtain ⟨n, hn, hm⟩ := hmotion
  let u : ρ.range := ⟨ρ n, ⟨n, rfl⟩⟩
  have hu : u ≠ 1 := fun he => hn (congrArg Subtype.val he)
  have hbound := Erdos1162.bochert_motion_of_two_pretransitive ρ.range hρ hnot u hu
  rw [← Nat.card_eq_fintype_card] at hbound
  exact hf.not_ge (hbound.trans ((Nat.mul_le_mul_left 10 hm).trans_eq (by omega)))

end Erdos1163

/-- info: 'Erdos1163.fixedPoints_card_le_twenty_mul_of_normalizer_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.fixedPoints_card_le_twenty_mul_of_normalizer_motion
