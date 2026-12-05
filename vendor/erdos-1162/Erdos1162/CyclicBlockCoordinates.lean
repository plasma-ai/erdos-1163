module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Cyclic block coordinates

Let `U` be a group of permutations of `X`. Cyclic block coordinates of modulus `p` for `U`,
indexed by `I`, are a bijection `φ : I × ℤ/p ≃ X` such that every `u ∈ U` acts by
`u (φ (i, a)) = φ (π(u)(i), a + δ(u, i))` for a permutation `π(u)` of `I` and displacements
`δ(u, i) ∈ ℤ/p`. Equivalently, they are a free cyclic symmetry `c` of `X` commuting with `U`,
here `c (φ (i, a)) = φ (i, a + 1)`, together with base points `t_i = φ (i, 0)`, one in each orbit
of `c`; these orbits are the blocks.

This file defines the coordinates, the free cyclic symmetry, the base points, the blocks, the
block permutation map `π : U →* Perm I`, the displacement `δ` and the block kernel `ker π`. It
proves the action formula, the cocycle rule, the embedding of the block kernel into `(ℤ/p)^I`
and the conjugation formula. The modulus `p` is an arbitrary natural number; `ℤ/0 = ℤ`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

variable {X : Type*}

/-- A point lies in the orbit of `x` under the powers of `c` when it is `c^n x` for an
integer `n`. -/
theorem mem_orbit_zpowers_iff {c : Perm X} {x y : X} :
    y ∈ orbit (Subgroup.zpowers c) x ↔ ∃ n : ℤ, (c ^ n) x = y := by
  rw [mem_orbit_iff, Subgroup.exists_zpowers]
  rfl

/-- Cyclic block coordinates of modulus `p` for a permutation group `U` on `X`, indexed by `I`:
a coordinate bijection `φ : I × ℤ/p ≃ X` such that every element of `U` permutes the blocks
`φ ({i} × ℤ/p)` and translates the second coordinate inside each block. -/
structure CyclicBlockCoordinates (U : Subgroup (Perm X)) (p : ℕ) (I : Type*) where
  /-- The coordinate bijection `(i, a) ↦ c^a t_i`. -/
  coordinateEquiv : I × ZMod p ≃ X
  /-- Every element of `U` acts by a permutation of the blocks and a translation in each. -/
  exists_apply_coordinateEquiv : ∀ u ∈ U, ∃ σ : I → I, ∃ d : I → ZMod p,
    ∀ i a, u (coordinateEquiv (i, a)) = coordinateEquiv (σ i, a + d i)

namespace CyclicBlockCoordinates

variable {U : Subgroup (Perm X)} {p : ℕ} {I : Type*} (C : CyclicBlockCoordinates U p I)

/-! ### The free cyclic symmetry and the base points -/

/-- The free cyclic symmetry `c`, the action of `1 ∈ ℤ/p`: `c (φ (i, a)) = φ (i, a + 1)`. -/
def cyclicSymmetry : Perm X :=
  (C.coordinateEquiv.symm.trans ((Equiv.refl I).prodCongr (Equiv.addRight 1))).trans
    C.coordinateEquiv

/-- The base point `t_i = φ (i, 0)` of the block with index `i`. -/
def basePoint (i : I) : X :=
  C.coordinateEquiv (i, 0)

/-- `φ (i, 0) = t_i`. -/
theorem coordinateEquiv_mk_zero (i : I) : C.coordinateEquiv (i, 0) = C.basePoint i :=
  rfl

/-- `φ⁻¹ (t_i) = (i, 0)`. -/
theorem coordinateEquiv_symm_basePoint (i : I) : C.coordinateEquiv.symm (C.basePoint i) = (i, 0) :=
  C.coordinateEquiv.symm_apply_apply (i, 0)

/-- `c (φ (i, a)) = φ (i, a + 1)`. -/
theorem cyclicSymmetry_coordinateEquiv (i : I) (a : ZMod p) :
    C.cyclicSymmetry (C.coordinateEquiv (i, a)) = C.coordinateEquiv (i, a + 1) := by
  simp [cyclicSymmetry]

/-- The power `c^n` translates the second coordinate by `n`. -/
theorem zpow_cyclicSymmetry_coordinateEquiv (n : ℤ) (i : I) (a : ZMod p) :
    (C.cyclicSymmetry ^ n) (C.coordinateEquiv (i, a)) = C.coordinateEquiv (i, a + n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Perm.mul_apply, cyclicSymmetry_coordinateEquiv, ih]
    congr 2
    push_cast
    ring
  | pred n ih =>
    have h : C.cyclicSymmetry⁻¹ (C.coordinateEquiv (i, a)) = C.coordinateEquiv (i, a - 1) := by
      rw [Perm.inv_eq_iff_eq, cyclicSymmetry_coordinateEquiv, sub_add_cancel]
    rw [zpow_sub_one, Perm.mul_apply, h, ih]
    congr 2
    push_cast
    ring

/-- The coordinate bijection is `φ (i, a) = c^a t_i`: `φ (i, n) = c^n t_i` for every integer
`n` representing `a`. -/
theorem coordinateEquiv_intCast (i : I) (n : ℤ) :
    C.coordinateEquiv (i, (n : ZMod p)) = (C.cyclicSymmetry ^ n) (C.basePoint i) := by
  rw [basePoint, zpow_cyclicSymmetry_coordinateEquiv, zero_add]

/-! ### The block permutation map and the displacement -/

/-- The coordinates of `u (φ (i, a))` are read off from the image of the base point `t_i`. -/
private theorem symm_apply_coordinateEquiv_eq (u : U) (i : I) (a : ZMod p) :
    C.coordinateEquiv.symm ((u : Perm X) (C.coordinateEquiv (i, a))) =
      ((C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).1,
        a + (C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).2) := by
  obtain ⟨σ, d, h⟩ := C.exists_apply_coordinateEquiv u u.2
  simp only [basePoint, h, zero_add, Equiv.symm_apply_apply]

/-- The coordinates of `(uv)(t_i)` from those of `v(t_i)` and of `u(t_j)`. -/
private theorem symm_apply_mul_basePoint (u v : U) (i : I) :
    C.coordinateEquiv.symm (((u * v : U) : Perm X) (C.basePoint i)) =
      ((C.coordinateEquiv.symm ((u : Perm X)
          (C.basePoint (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).1))).1,
        (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).2 +
          (C.coordinateEquiv.symm ((u : Perm X)
            (C.basePoint (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).1))).2) := by
  rw [← C.symm_apply_coordinateEquiv_eq u
      (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).1
      (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).2,
    Prod.mk.eta, Equiv.apply_symm_apply, Subgroup.coe_mul, Perm.mul_apply]

/-- The block permutation map `π`: `u` carries the block of `t_i` onto the block of
`t_{π(u)(i)}`. -/
def blockPerm : U →* Perm I where
  toFun u :=
    { toFun := fun i => (C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).1
      invFun := fun i => (C.coordinateEquiv.symm (((u⁻¹ : U) : Perm X) (C.basePoint i))).1
      left_inv := fun i => by
        have h := congrArg Prod.fst (C.symm_apply_mul_basePoint u⁻¹ u i)
        rw [inv_mul_cancel, Subgroup.coe_one, Perm.one_apply, coordinateEquiv_symm_basePoint] at h
        exact h.symm
      right_inv := fun i => by
        have h := congrArg Prod.fst (C.symm_apply_mul_basePoint u u⁻¹ i)
        rw [mul_inv_cancel, Subgroup.coe_one, Perm.one_apply, coordinateEquiv_symm_basePoint] at h
        exact h.symm }
  map_one' := Equiv.ext fun i => by
    show (C.coordinateEquiv.symm (((1 : U) : Perm X) (C.basePoint i))).1 = i
    rw [Subgroup.coe_one, Perm.one_apply, coordinateEquiv_symm_basePoint]
  map_mul' u v := Equiv.ext fun i => by
    exact (congrArg Prod.fst (C.symm_apply_mul_basePoint u v i) :)

/-- The displacement `δ(u, i) ∈ ℤ/p`, with `u t_i = c^{δ(u, i)} t_{π(u)(i)}`. -/
def displacement (u : U) (i : I) : ZMod p :=
  (C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).2

/-- `π(u)(i)` is the block coordinate of `u t_i`. -/
theorem blockPerm_apply (u : U) (i : I) :
    C.blockPerm u i = (C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).1 :=
  rfl

/-- The action formula: `u (φ (i, a)) = φ (π(u)(i), a + δ(u, i))`. -/
theorem apply_coordinateEquiv (u : U) (i : I) (a : ZMod p) :
    (u : Perm X) (C.coordinateEquiv (i, a)) =
      C.coordinateEquiv (C.blockPerm u i, a + C.displacement u i) :=
  C.coordinateEquiv.symm_apply_eq.mp (C.symm_apply_coordinateEquiv_eq u i a)

/-- `u t_i = c^{δ(u, i)} t_{π(u)(i)}`. -/
theorem apply_basePoint (u : U) (i : I) :
    (u : Perm X) (C.basePoint i) = C.coordinateEquiv (C.blockPerm u i, C.displacement u i) := by
  rw [basePoint, apply_coordinateEquiv, zero_add]

/-- The action formula with integer powers: `u (c^n t_i) = c^{n + δ(u, i)} t_{π(u)(i)}`. -/
theorem apply_zpow_cyclicSymmetry_basePoint (u : U) (i : I) (n : ℤ) :
    (u : Perm X) ((C.cyclicSymmetry ^ n) (C.basePoint i)) =
      (C.cyclicSymmetry ^ (n + ((C.displacement u i).cast : ℤ)))
        (C.basePoint (C.blockPerm u i)) := by
  rw [← C.coordinateEquiv_intCast i n, apply_coordinateEquiv,
    ← C.coordinateEquiv_intCast (C.blockPerm u i), Int.cast_add, ZMod.intCast_zmod_cast]

/-- `π(u)` and `δ(u, ·)` are determined by the action of `u` in coordinates; in particular
`δ(u, i)` is the unique `a` with `u t_i = c^a t_{π(u)(i)}`. -/
theorem apply_coordinateEquiv_eq_iff {u : U} {i j : I} {a b : ZMod p} :
    (u : Perm X) (C.coordinateEquiv (i, a)) = C.coordinateEquiv (j, b) ↔
      C.blockPerm u i = j ∧ a + C.displacement u i = b := by
  rw [apply_coordinateEquiv, C.coordinateEquiv.injective.eq_iff, Prod.mk.injEq]

/-- The action formula through the inverse of the coordinate bijection. -/
theorem coordinateEquiv_symm_apply (u : U) (x : X) :
    C.coordinateEquiv.symm ((u : Perm X) x) =
      (C.blockPerm u (C.coordinateEquiv.symm x).1,
        (C.coordinateEquiv.symm x).2 + C.displacement u (C.coordinateEquiv.symm x).1) := by
  rw [Equiv.symm_apply_eq, ← apply_coordinateEquiv, Prod.mk.eta, Equiv.apply_symm_apply]

/-! ### The free cyclic symmetry -/

/-- The free cyclic symmetry commutes with every element of `U`. -/
theorem cyclicSymmetry_mem_centralizer :
    C.cyclicSymmetry ∈ Subgroup.centralizer (U : Set (Perm X)) := by
  rw [Subgroup.mem_centralizer_iff]
  intro u hu
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := C.coordinateEquiv.surjective x
  have h : ∀ i a, u (C.coordinateEquiv (i, a)) =
      C.coordinateEquiv (C.blockPerm ⟨u, hu⟩ i, a + C.displacement ⟨u, hu⟩ i) :=
    C.apply_coordinateEquiv ⟨u, hu⟩
  rw [Perm.mul_apply, Perm.mul_apply, cyclicSymmetry_coordinateEquiv, h, h,
    cyclicSymmetry_coordinateEquiv, add_right_comm]

/-- `c^p = 1`. -/
theorem cyclicSymmetry_pow_eq_one : C.cyclicSymmetry ^ p = 1 := by
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := C.coordinateEquiv.surjective x
  rw [← zpow_natCast, zpow_cyclicSymmetry_coordinateEquiv, Int.cast_natCast, ZMod.natCast_self,
    add_zero, Perm.one_apply]

/-- The free cyclic symmetry acts freely: `c^n` fixes no point unless `n = 0` in `ℤ/p`. -/
theorem zpow_cyclicSymmetry_apply_ne {n : ℤ} (hn : (n : ZMod p) ≠ 0) (x : X) :
    (C.cyclicSymmetry ^ n) x ≠ x := by
  obtain ⟨⟨i, a⟩, rfl⟩ := C.coordinateEquiv.surjective x
  rw [zpow_cyclicSymmetry_coordinateEquiv, Ne, C.coordinateEquiv.injective.eq_iff, Prod.mk.injEq]
  simpa using hn

/-! ### Blocks -/

/-- The block with index `i`: the orbit of the base point `t_i` under the free cyclic
symmetry. -/
def block (i : I) : Set X :=
  orbit (Subgroup.zpowers C.cyclicSymmetry) (C.basePoint i)

/-- `x` lies in the block of `t_i` iff the block coordinate of `x` is `i`. -/
theorem mem_block_iff {x : X} {i : I} : x ∈ C.block i ↔ (C.coordinateEquiv.symm x).1 = i := by
  rw [block, mem_orbit_zpowers_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rw [← coordinateEquiv_intCast, Equiv.symm_apply_apply]
  · rintro rfl
    refine ⟨(C.coordinateEquiv.symm x).2.cast, ?_⟩
    rw [← coordinateEquiv_intCast, ZMod.intCast_zmod_cast, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The point `φ (i, a)` lies in the block of `t_i`. -/
theorem coordinateEquiv_mem_block (i : I) (a : ZMod p) : C.coordinateEquiv (i, a) ∈ C.block i := by
  rw [mem_block_iff, Equiv.symm_apply_apply]

/-- Distinct indices give distinct blocks. -/
theorem block_injective : Function.Injective C.block := by
  intro i j h
  have hi := C.coordinateEquiv_mem_block i 0
  rwa [h, mem_block_iff, Equiv.symm_apply_apply] at hi

/-- The base points meet every block once: sending `i` to the orbit of `t_i` under the free
cyclic symmetry is a bijection from `I` to the set of blocks. -/
theorem bijective_mk_basePoint :
    Function.Bijective fun i =>
      (Quotient.mk'' (C.basePoint i) :
        orbitRel.Quotient (Subgroup.zpowers C.cyclicSymmetry) X) := by
  constructor
  · intro i j h
    have h' : C.basePoint i ∈ C.block j := Quotient.eq''.mp h
    rwa [mem_block_iff, coordinateEquiv_symm_basePoint] at h'
  · intro q
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
    exact ⟨(C.coordinateEquiv.symm x).1,
      Quotient.eq''.mpr (mem_orbit_symm.mp ((C.mem_block_iff).mpr rfl))⟩

/-- `u` carries the block of `t_i` onto the block of `t_{π(u)(i)}`. -/
theorem image_block (u : U) (i : I) : (u : Perm X) '' C.block i = C.block (C.blockPerm u i) := by
  ext y
  rw [Set.mem_image, mem_block_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_block_iff] at hx
    rw [coordinateEquiv_symm_apply, hx]
  · intro hy
    refine ⟨(u : Perm X).symm y, ?_, Equiv.apply_symm_apply _ _⟩
    rw [mem_block_iff]
    apply (C.blockPerm u).injective
    have h := congrArg Prod.fst (C.coordinateEquiv_symm_apply u ((u : Perm X).symm y))
    rw [Equiv.apply_symm_apply] at h
    rw [← hy, h]

/-! ### Counting -/

include C in
/-- `|X| = p |I|`. -/
theorem card_eq : Nat.card X = p * Nat.card I := by
  rw [← Nat.card_congr C.coordinateEquiv, Nat.card_prod, Nat.card_zmod, mul_comm]

include C in
/-- When `X` is finite, so is the index set. -/
theorem finite_index [Finite X] : Finite I :=
  have : Finite (I × ZMod p) := Finite.of_equiv X C.coordinateEquiv.symm
  Finite.of_injective (fun i => (i, (0 : ZMod p))) fun _ _ h => (Prod.mk.inj h).1

include C in
/-- For modulus `0` the blocks are infinite, so a finite set has no blocks. -/
theorem isEmpty_index_of_modulus_eq_zero [Finite X] (hp : p = 0) : IsEmpty I := by
  subst hp
  by_contra h
  rw [not_isEmpty_iff] at h
  exact (Finite.of_equiv X C.coordinateEquiv.symm).false

include C in
/-- For modulus `0` a finite set with cyclic block coordinates is empty. -/
theorem isEmpty_of_modulus_eq_zero [Finite X] (hp : p = 0) : IsEmpty X :=
  have := C.isEmpty_index_of_modulus_eq_zero hp
  C.coordinateEquiv.symm.isEmpty

/-! ### The cocycle rule -/

/-- The cocycle rule: `δ(uv, i) = δ(v, i) + δ(u, π(v)(i))`. -/
theorem displacement_mul (u v : U) (i : I) :
    C.displacement (u * v) i = C.displacement v i + C.displacement u (C.blockPerm v i) := by
  exact congrArg Prod.snd (C.symm_apply_mul_basePoint u v i)

/-- `δ(1) = 0`. -/
theorem displacement_one : C.displacement 1 = 0 := by
  funext i
  show (C.coordinateEquiv.symm (((1 : U) : Perm X) (C.basePoint i))).2 = 0
  rw [Subgroup.coe_one, Perm.one_apply, coordinateEquiv_symm_basePoint]

/-- `δ(u⁻¹, i) = -δ(u, π(u)⁻¹(i))`. -/
theorem displacement_inv (u : U) (i : I) :
    C.displacement u⁻¹ i = -C.displacement u ((C.blockPerm u)⁻¹ i) := by
  -- `u` carries `u⁻¹ t_i = φ (π(u)⁻¹(i), δ(u⁻¹, i))` back to `t_i = φ (i, 0)`
  have h : (u : Perm X) (C.coordinateEquiv ((C.blockPerm u)⁻¹ i, C.displacement u⁻¹ i)) =
      C.coordinateEquiv (i, 0) := by
    rw [← map_inv C.blockPerm u, ← C.apply_basePoint u⁻¹ i, ← Perm.mul_apply, ← Subgroup.coe_mul,
      mul_inv_cancel, Subgroup.coe_one, Perm.one_apply, coordinateEquiv_mk_zero]
  exact eq_neg_of_add_eq_zero_left (C.apply_coordinateEquiv_eq_iff.mp h).2

/-! ### The block kernel -/

/-- The block kernel `K = ker π`: the elements of `U` that map every block to itself. -/
abbrev blockKernel : Subgroup U :=
  C.blockPerm.ker

/-- `u ∈ K` iff `π(u)` fixes every index. -/
theorem mem_blockKernel {u : U} : u ∈ C.blockKernel ↔ ∀ i, C.blockPerm u i = i := by
  rw [MonoidHom.mem_ker, Perm.ext_iff]
  rfl

/-- `u ∈ K` iff `u` maps every block to itself. -/
theorem mem_blockKernel_iff_image_block {u : U} :
    u ∈ C.blockKernel ↔ ∀ i, (u : Perm X) '' C.block i = C.block i := by
  simp only [mem_blockKernel, image_block, C.block_injective.eq_iff]

/-- The action formula on the block kernel: `k (φ (i, a)) = φ (i, a + δ(k, i))`. -/
theorem apply_coordinateEquiv_of_mem_blockKernel {k : U} (hk : k ∈ C.blockKernel) (i : I)
    (a : ZMod p) :
    (k : Perm X) (C.coordinateEquiv (i, a)) = C.coordinateEquiv (i, a + C.displacement k i) := by
  rw [apply_coordinateEquiv, C.mem_blockKernel.mp hk]

/-- Right multiplication by an element of the block kernel adds its displacement vector. -/
theorem displacement_mul_of_mem_blockKernel (u : U) {k : U} (hk : k ∈ C.blockKernel) :
    C.displacement (u * k) = C.displacement u + C.displacement k := by
  funext i
  rw [displacement_mul, C.mem_blockKernel.mp hk, Pi.add_apply, add_comm]

/-- `δ(k⁻¹) = -δ(k)` for `k ∈ K`. -/
theorem displacement_inv_of_mem_blockKernel {k : U} (hk : k ∈ C.blockKernel) :
    C.displacement k⁻¹ = -C.displacement k := by
  funext i
  rw [displacement_inv, MonoidHom.mem_ker.mp hk, inv_one, Perm.one_apply, Pi.neg_apply]

/-- The displacement vector `k ↦ δ(k)` on the block kernel, a homomorphism into the additive
group `(ℤ/p)^I`. -/
def displacementVector : C.blockKernel →* Multiplicative (I → ZMod p) where
  toFun k := Multiplicative.ofAdd (C.displacement k)
  map_one' := by
    simp only [Subgroup.coe_one, displacement_one, ofAdd_zero]
  map_mul' k l := by
    simp only [Subgroup.coe_mul, C.displacement_mul_of_mem_blockKernel _ l.2, ofAdd_add]

/-- The displacement vector of `k` is `δ(k)`. -/
theorem displacementVector_apply (k : C.blockKernel) :
    C.displacementVector k = Multiplicative.ofAdd (C.displacement k) :=
  rfl

/-- An element of the block kernel is determined by its displacement vector. -/
theorem displacementVector_injective : Function.Injective C.displacementVector := by
  intro k l h
  rw [displacementVector_apply, displacementVector_apply] at h
  have h' : C.displacement k = C.displacement l := Multiplicative.ofAdd.injective h
  apply Subtype.ext
  apply Subtype.ext
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := C.coordinateEquiv.surjective x
  rw [C.apply_coordinateEquiv_of_mem_blockKernel k.2,
    C.apply_coordinateEquiv_of_mem_blockKernel l.2, h']

/-- The block kernel is abelian. -/
instance blockKernel_isMulCommutative : IsMulCommutative C.blockKernel :=
  ⟨⟨fun k l => C.displacementVector_injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Every element of the block kernel has order dividing `p`. -/
theorem pow_eq_one_of_mem_blockKernel {k : U} (hk : k ∈ C.blockKernel) : k ^ p = 1 := by
  have h : (⟨k, hk⟩ : C.blockKernel) ^ p = 1 := by
    apply C.displacementVector_injective
    rw [map_pow, map_one, displacementVector_apply, ← ofAdd_nsmul, ← ofAdd_zero]
    congr 1
    funext i
    simp
  simpa using congrArg Subtype.val h

/-- The block kernel has at most `p^{|I|}` elements. -/
theorem card_blockKernel_le [NeZero p] [Finite I] : Nat.card C.blockKernel ≤ p ^ Nat.card I := by
  have h := Nat.card_le_card_of_injective _ C.displacementVector_injective
  rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod] at h

/-- The image `δ(H)` of a subgroup `H` of the block kernel, a `ℤ/p`-submodule of `(ℤ/p)^I`. -/
def displacementSubmodule (H : Subgroup U) (hH : H ≤ C.blockKernel) :
    Submodule (ZMod p) (I → ZMod p) :=
  AddSubgroup.toZModSubmodule p
    { carrier := C.displacement '' H
      add_mem' := by
        rintro _ _ ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
        exact ⟨k * l, H.mul_mem hk hl, C.displacement_mul_of_mem_blockKernel k (hH hl)⟩
      zero_mem' := ⟨1, H.one_mem, C.displacement_one⟩
      neg_mem' := by
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨k⁻¹, H.inv_mem hk, C.displacement_inv_of_mem_blockKernel (hH hk)⟩ }

/-- The submodule `δ(H)` is the set `δ(H)`. -/
theorem coe_displacementSubmodule (H : Subgroup U) (hH : H ≤ C.blockKernel) :
    (C.displacementSubmodule H hH : Set (I → ZMod p)) = C.displacement '' H :=
  rfl

/-- `v ∈ δ(H)` iff `v = δ(k)` for some `k ∈ H`. -/
theorem mem_displacementSubmodule {H : Subgroup U} {hH : H ≤ C.blockKernel} {v : I → ZMod p} :
    v ∈ C.displacementSubmodule H hH ↔ ∃ k ∈ H, C.displacement k = v :=
  Iff.rfl

/-! ### Conjugation -/

/-- Conjugation by `u` permutes the displacement vector:
`δ(u k u⁻¹, i) = δ(k, π(u)⁻¹(i))`. -/
theorem displacement_conj (u : U) {k : U} (hk : k ∈ C.blockKernel) (i : I) :
    C.displacement (u * k * u⁻¹) i = C.displacement k ((C.blockPerm u)⁻¹ i) := by
  rw [displacement_mul, C.displacement_mul_of_mem_blockKernel _ hk, Pi.add_apply,
    displacement_inv, map_inv C.blockPerm u, neg_add_cancel_left]

/-- In vector form, `δ(u k u⁻¹) = π(u) δ(k)` for the coordinate action
`(σ v)_i = v_{σ⁻¹(i)}`. -/
theorem displacement_conj_eq_comp (u : U) {k : U} (hk : k ∈ C.blockKernel) :
    C.displacement (u * k * u⁻¹) = C.displacement k ∘ ⇑(C.blockPerm u)⁻¹ :=
  funext (C.displacement_conj u hk)

/-- The image of a subgroup of the block kernel normal in `U` is invariant under the
coordinate action `(σ v)_i = v_{σ⁻¹(i)}` of `π(U)`. -/
theorem comp_inv_mem_displacementSubmodule {H : Subgroup U} (hH : H ≤ C.blockKernel) [H.Normal]
    {σ : Perm I} (hσ : σ ∈ C.blockPerm.range) {v : I → ZMod p}
    (hv : v ∈ C.displacementSubmodule H hH) : v ∘ ⇑σ⁻¹ ∈ C.displacementSubmodule H hH := by
  obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hσ
  obtain ⟨k, hk, rfl⟩ := C.mem_displacementSubmodule.mp hv
  exact C.mem_displacementSubmodule.mpr
    ⟨u * k * u⁻¹, ‹H.Normal›.conj_mem k hk u, C.displacement_conj_eq_comp u (hH hk)⟩

/-! ### Transitivity on the blocks -/

/-- `π(U)` is transitive on `I` iff every `i` is sent to every `j` by some `π(u)`. -/
theorem isPretransitive_range_blockPerm_iff :
    IsPretransitive C.blockPerm.range I ↔ ∀ i j, ∃ u : U, C.blockPerm u i = j := by
  constructor
  · intro h i j
    obtain ⟨⟨σ, hσ⟩, hij⟩ := h.exists_smul_eq i j
    obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hσ
    exact ⟨u, hij⟩
  · intro h
    refine ⟨fun i j => ?_⟩
    obtain ⟨u, hu⟩ := h i j
    exact ⟨⟨C.blockPerm u, MonoidHom.mem_range.mpr ⟨u, rfl⟩⟩, hu⟩

/-- If `U` is transitive on the points, then `π(U)` is transitive on the blocks. -/
theorem isPretransitive_range_blockPerm (hU : IsPretransitive U X) :
    IsPretransitive C.blockPerm.range I := by
  rw [isPretransitive_range_blockPerm_iff]
  intro i j
  obtain ⟨u, hu⟩ := hU.exists_smul_eq (C.basePoint i) (C.basePoint j)
  have h : (u : Perm X) (C.coordinateEquiv (i, 0)) = C.coordinateEquiv (j, 0) := hu
  exact ⟨u, (C.apply_coordinateEquiv_eq_iff.mp h).1⟩

end CyclicBlockCoordinates

end Erdos1162
