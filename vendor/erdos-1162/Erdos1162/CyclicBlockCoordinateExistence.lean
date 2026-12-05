module

public import Erdos1162.CyclicBlockCoordinateChange
public import Mathlib.GroupTheory.PGroup
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Existence of cyclic block coordinates

A free cyclic symmetry `c` commuting with a permutation group `U`, together with base points
meeting every orbit of `c` once, gives cyclic block coordinates `φ (i, a) = c^a t_i`.

The centralizer of a transitive group acts freely, so a central element `z` of order `p` of a
transitive group is a free cyclic symmetry, and its orbits are the blocks of cyclic block
coordinates of modulus `p`. A transitive `p`-group on a finite set of more than one point has
such a central element, so it has cyclic block coordinates of modulus `p` indexed by any set with
`|X| / p` elements, and the induced group on the blocks is again a transitive `p`-group.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

variable {X : Type*}

/-- With `c^p = 1`, the power `c^n` depends only on `n` modulo `p`. -/
private theorem zpow_eq_zpow_of_intCast_eq {p : ℕ} {c : Perm X} (hcp : c ^ p = 1) {m n : ℤ}
    (h : (m : ZMod p) = n) : c ^ m = c ^ n := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m n p).mp h
  rw [sub_eq_iff_eq_add'.mp hk, zpow_add, zpow_mul, zpow_natCast, hcp, one_zpow, mul_one]

/-- If `c^p = 1`, every power of `c` fixing a point is trivial modulo `p`, and the points `t_i`
meet every orbit of `c` once, then `(i, a) ↦ c^a t_i` is a bijection from `I × ℤ/p` to `X`. -/
theorem bijective_zpow_cast_apply {p : ℕ} {I : Type*} {c : Perm X} {t : I → X}
    (hcp : c ^ p = 1) (hfree : ∀ n : ℤ, (n : ZMod p) ≠ 0 → ∀ x, (c ^ n) x ≠ x)
    (ht : Function.Bijective fun i =>
      (Quotient.mk'' (t i) : orbitRel.Quotient (Subgroup.zpowers c) X)) :
    Function.Bijective fun y : I × ZMod p => (c ^ (y.2.cast : ℤ)) (t y.1) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    dsimp only at h
    -- the two points lie in the same orbit, so `i = j`
    have hij : i = j := ht.1 (Quotient.eq''.mpr (mem_orbit_zpowers_iff.mpr
      ⟨-(a.cast : ℤ) + b.cast, by rw [zpow_add, Perm.mul_apply, ← h, ← Perm.mul_apply,
        ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩))
    rw [hij] at h
    -- `c^(b - a)` fixes the point `c^a t_j`, so `a = b`
    have hab : ((b.cast - a.cast : ℤ) : ZMod p) = 0 := by
      by_contra hne
      apply hfree _ hne ((c ^ (a.cast : ℤ)) (t j))
      rw [← Perm.mul_apply, ← zpow_add, sub_add_cancel, h]
    rw [Int.cast_sub, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast, sub_eq_zero] at hab
    rw [hij, hab]
  · intro x
    obtain ⟨i, hi⟩ := ht.2 (Quotient.mk'' x)
    obtain ⟨n, hn⟩ := mem_orbit_zpowers_iff.mp (Quotient.eq''.mp hi)
    refine ⟨(i, ((-n : ℤ) : ZMod p)), ?_⟩
    dsimp only
    rw [zpow_eq_zpow_of_intCast_eq hcp (ZMod.intCast_zmod_cast ((-n : ℤ) : ZMod p)), ← hn,
      ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]

namespace CyclicBlockCoordinates

variable {U : Subgroup (Perm X)} {p : ℕ} {I : Type*}

/-! ### Coordinates from a free cyclic symmetry and base points -/

/-- Cyclic block coordinates `φ (i, a) = c^a t_i` from a free cyclic symmetry `c` commuting with
`U` and base points `t` meeting every orbit of `c` once. -/
noncomputable def ofCyclicSymmetry (c : Perm X) (t : I → X)
    (hc : c ∈ Subgroup.centralizer (U : Set (Perm X))) (hcp : c ^ p = 1)
    (hfree : ∀ n : ℤ, (n : ZMod p) ≠ 0 → ∀ x, (c ^ n) x ≠ x)
    (ht : Function.Bijective fun i =>
      (Quotient.mk'' (t i) : orbitRel.Quotient (Subgroup.zpowers c) X)) :
    CyclicBlockCoordinates U p I where
  coordinateEquiv := Equiv.ofBijective _ (bijective_zpow_cast_apply hcp hfree ht)
  exists_apply_coordinateEquiv u hu := by
    let e := Equiv.ofBijective _ (bijective_zpow_cast_apply hcp hfree ht)
    refine ⟨fun i => (e.symm (u (t i))).1, fun i => (e.symm (u (t i))).2, fun i a => ?_⟩
    obtain ⟨⟨j, b⟩, hjb⟩ : ∃ y, e.symm (u (t i)) = y := ⟨_, rfl⟩
    have hti : u (t i) = (c ^ (b.cast : ℤ)) (t j) := e.symm_apply_eq.mp hjb
    show u ((c ^ (a.cast : ℤ)) (t i)) =
      (c ^ ((a + (e.symm (u (t i))).2).cast : ℤ)) (t (e.symm (u (t i))).1)
    have hcomm : Commute u c := Subgroup.mem_centralizer_iff.mp hc u hu
    rw [hjb, ← Perm.mul_apply, (hcomm.zpow_right _).eq, Perm.mul_apply, hti, ← Perm.mul_apply,
      ← zpow_add]
    congr 1
    apply zpow_eq_zpow_of_intCast_eq hcp
    rw [Int.cast_add, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast]

section ofCyclicSymmetry

variable (c : Perm X) (t : I → X) (hc : c ∈ Subgroup.centralizer (U : Set (Perm X)))
  (hcp : c ^ p = 1) (hfree : ∀ n : ℤ, (n : ZMod p) ≠ 0 → ∀ x, (c ^ n) x ≠ x)
  (ht : Function.Bijective fun i =>
    (Quotient.mk'' (t i) : orbitRel.Quotient (Subgroup.zpowers c) X))

/-- The coordinate bijection of `ofCyclicSymmetry` is `(i, a) ↦ c^a t_i`. -/
theorem ofCyclicSymmetry_coordinateEquiv (i : I) (a : ZMod p) :
    (ofCyclicSymmetry c t hc hcp hfree ht).coordinateEquiv (i, a) = (c ^ (a.cast : ℤ)) (t i) :=
  rfl

/-- The free cyclic symmetry of `ofCyclicSymmetry` is `c`. -/
theorem ofCyclicSymmetry_cyclicSymmetry :
    (ofCyclicSymmetry c t hc hcp hfree ht).cyclicSymmetry = c := by
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := (ofCyclicSymmetry c t hc hcp hfree ht).coordinateEquiv.surjective x
  rw [cyclicSymmetry_coordinateEquiv, ofCyclicSymmetry_coordinateEquiv,
    ofCyclicSymmetry_coordinateEquiv, ← Perm.mul_apply, ← zpow_one_add]
  congr 1
  apply zpow_eq_zpow_of_intCast_eq hcp
  rw [Int.cast_add, Int.cast_one, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast, add_comm]

/-- The base points of `ofCyclicSymmetry` are `t`. -/
theorem ofCyclicSymmetry_basePoint : (ofCyclicSymmetry c t hc hcp hfree ht).basePoint = t := by
  funext i
  show (c ^ ((0 : ZMod p).cast : ℤ)) (t i) = t i
  rw [ZMod.cast_zero, zpow_zero, Perm.one_apply]

end ofCyclicSymmetry

end CyclicBlockCoordinates

/-! ### The centralizer of a transitive group -/

variable {U : Subgroup (Perm X)}

/-- The centralizer of a transitive group acts freely: a permutation commuting with every
element of a transitive group `U` and fixing a point is the identity. -/
theorem eq_one_of_mem_centralizer_of_apply_eq (hU : IsPretransitive U X) {c : Perm X}
    (hc : c ∈ Subgroup.centralizer (U : Set (Perm X))) {x : X} (hx : c x = x) : c = 1 := by
  ext y
  obtain ⟨u, rfl⟩ := hU.exists_smul_eq x y
  show c ((u : Perm X) x) = (u : Perm X) x
  rw [← Perm.mul_apply, ← Subgroup.mem_centralizer_iff.mp hc u u.2, Perm.mul_apply, hx]

/-- An element of the centre of `U` commutes with every element of `U`. -/
private theorem coe_mem_centralizer_of_mem_center {z : U} (hz : z ∈ Subgroup.center U) :
    (z : Perm X) ∈ Subgroup.centralizer (U : Set (Perm X)) := by
  rw [Subgroup.mem_centralizer_iff]
  intro u hu
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨u, hu⟩)

/-- A power of a central element of a transitive group that fixes a point is trivial. -/
theorem zpow_eq_one_of_mem_center_of_apply_eq (hU : IsPretransitive U X) {z : U}
    (hz : z ∈ Subgroup.center U) (m : ℤ) {x : X} (hx : ((z : Perm X) ^ m) x = x) :
    z ^ m = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_zpow, Subgroup.coe_one]
  exact eq_one_of_mem_centralizer_of_apply_eq hU
    (Subgroup.zpow_mem _ (coe_mem_centralizer_of_mem_center hz) m) hx

/-- A nontrivial central element of a transitive group has no fixed point. -/
theorem apply_ne_of_mem_center (hU : IsPretransitive U X) {z : U} (hz : z ∈ Subgroup.center U)
    (hz1 : z ≠ 1) (x : X) : (z : Perm X) x ≠ x := fun hx =>
  hz1 (Subtype.ext (eq_one_of_mem_centralizer_of_apply_eq hU
    (coe_mem_centralizer_of_mem_center hz) hx))

/-! ### Coordinates from a central element -/

namespace CyclicBlockCoordinates

variable {p : ℕ}

/-- Cyclic block coordinates from a central element `z` of order `p` of a transitive group `U`:
the blocks are the orbits of `z`, indexed by themselves, and `t` chooses one point in each
orbit. -/
noncomputable def ofCenter (hU : IsPretransitive U X) {z : U} (hz : z ∈ Subgroup.center U)
    (hzp : orderOf z = p) (t : orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X → X)
    (ht : ∀ q, Quotient.mk'' (t q) = q) :
    CyclicBlockCoordinates U p (orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X) :=
  ofCyclicSymmetry (z : Perm X) t (by exact coe_mem_centralizer_of_mem_center hz)
    (by rw [← hzp, ← Subgroup.orderOf_coe]; exact pow_orderOf_eq_one _)
    (by
      intro n hn x hx
      apply hn
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hzp, orderOf_dvd_iff_zpow_eq_one]
      exact zpow_eq_one_of_mem_center_of_apply_eq hU hz n hx)
    (by
      refine ⟨fun q q' h => ?_, fun q => ⟨q, ht q⟩⟩
      simpa only [ht] using h)

section ofCenter

variable (hU : IsPretransitive U X) {z : U} (hz : z ∈ Subgroup.center U) (hzp : orderOf z = p)
  (t : orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X → X)
  (ht : ∀ q, Quotient.mk'' (t q) = q)

/-- The free cyclic symmetry of the coordinates from `z` is `z`. -/
theorem ofCenter_cyclicSymmetry : (ofCenter hU hz hzp t ht).cyclicSymmetry = (z : Perm X) :=
  ofCyclicSymmetry_cyclicSymmetry ..

/-- The base points of `ofCenter` are the chosen points `t`. -/
theorem ofCenter_basePoint : (ofCenter hU hz hzp t ht).basePoint = t :=
  ofCyclicSymmetry_basePoint ..

/-- The block index of a point is its orbit under `z`. -/
theorem ofCenter_coordinateEquiv_symm_fst (x : X) :
    ((ofCenter hU hz hzp t ht).coordinateEquiv.symm x).1 = Quotient.mk'' x := by
  obtain ⟨⟨q, a⟩, rfl⟩ := (ofCenter hU hz hzp t ht).coordinateEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  show q = Quotient.mk'' (((z : Perm X) ^ (a.cast : ℤ)) (t q))
  exact (ht q).symm.trans
    (Quotient.eq''.mpr (mem_orbit_symm.mp (mem_orbit_zpowers_iff.mpr ⟨_, rfl⟩)))

/-- The block permutation map of the coordinates from `z` is the permutation of the orbits of
`z` induced by `U`. -/
theorem ofCenter_blockPerm_mk (u : U) (x : X) :
    (ofCenter hU hz hzp t ht).blockPerm u (Quotient.mk'' x) = Quotient.mk'' ((u : Perm X) x) := by
  rw [← ofCenter_coordinateEquiv_symm_fst hU hz hzp t ht x,
    ← ofCenter_coordinateEquiv_symm_fst hU hz hzp t ht ((u : Perm X) x),
    coordinateEquiv_symm_apply]

end ofCenter

end CyclicBlockCoordinates

/-! ### Transitive `p`-groups -/

variable {p : ℕ}

/-- The centre of a transitive `p`-group on a finite set of more than one point contains an
element of order `p`. -/
theorem exists_central_orderOf_eq_of_isPGroup [Fact p.Prime] [Finite X] (hX : 1 < Nat.card X)
    (hU : IsPretransitive U X) (hUp : IsPGroup p U) :
    ∃ z ∈ Subgroup.center U, orderOf z = p := by
  -- if `U` were trivial, transitivity would make all points of `X` equal
  have : Nontrivial U := by
    by_contra hU1
    rw [not_nontrivial_iff_subsingleton] at hU1
    refine hX.not_ge (Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y => ?_⟩)
    obtain ⟨u, rfl⟩ := hU.exists_smul_eq x y
    rw [Subsingleton.elim u 1, one_smul]
  -- the centre contains some `g ≠ 1`, whose order is a power `p^(m + 1)` of `p`
  obtain ⟨g, hg, hg1⟩ := (Subgroup.nontrivial_iff_exists_ne_one _).mp hUp.center_nontrivial
  obtain ⟨_ | m, hm⟩ := IsPGroup.iff_orderOf.mp hUp g
  · exact absurd (orderOf_eq_one_iff.mp (by rw [hm, pow_zero])) hg1
  -- the central power `g^(p^m)` has order `p^(m + 1) / p^m = p`
  have hp : p.Prime := Fact.out
  refine ⟨g ^ p ^ m, Subgroup.pow_mem _ hg _, ?_⟩
  rw [orderOf_pow_of_dvd (pow_ne_zero m hp.ne_zero) (by rw [hm]; exact pow_dvd_pow p m.le_succ),
    hm, pow_succ, Nat.mul_div_cancel_left p (pow_pos hp.pos m)]

/-- A transitive `p`-group on a finite set of more than one point has cyclic block coordinates
of modulus `p`, indexed by any set `J` with `|X| / p` elements, for which the induced group
`π(U)` is a transitive `p`-group on `J`. -/
theorem exists_cyclicBlockCoordinates_of_isPGroup [Fact p.Prime] [Finite X]
    (hX : 1 < Nat.card X) (hU : IsPretransitive U X) (hUp : IsPGroup p U) (J : Type*)
    (hJ : Nat.card J = Nat.card X / p) :
    ∃ C : CyclicBlockCoordinates U p J,
      IsPretransitive C.blockPerm.range J ∧ IsPGroup p C.blockPerm.range := by
  obtain ⟨z, hz, hzp⟩ := exists_central_orderOf_eq_of_isPGroup hX hU hUp
  let C₀ := CyclicBlockCoordinates.ofCenter hU hz hzp Quotient.out Quotient.out_eq'
  have := Finite.one_lt_card_iff_nontrivial.mp hX
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have : Nonempty (orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X) := ⟨Quotient.mk'' x⟩
  have hcard : Nat.card (orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X) = Nat.card J := by
    rw [hJ, C₀.card_eq, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  have : Finite J := Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Nat.card_pos.ne')
  obtain ⟨e⟩ := Finite.card_eq.mp hcard
  refine ⟨C₀.reindex e, ?_, ?_⟩
  · rw [CyclicBlockCoordinates.isPretransitive_reindex_iff]
    exact C₀.isPretransitive_range_blockPerm hU
  · exact hUp.of_surjective _ (C₀.reindex e).blockPerm.rangeRestrict_surjective

end Erdos1162
