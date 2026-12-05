module

public import Erdos1162.CenterlessKernelLifting
public import Erdos1162.MinimalNormalSubgroup
public import Erdos1162.OrbitQuotientCover
public import Erdos1162.QuotientFixingCover
public import Mathlib.Tactic.Ring

/-!
# Quotient-map weight for a semisimple kernel cover

For `J ≤ S_b`, let `D` decompose `M ◁ U` as a positive direct power of a centerless simple group. A
surjection from `C ≤ S_v` onto `U ⧸ M` gives
`|OrbitQuotientMap J U| ≤ semisimpleCoverWeight (U ⧸ M) D b · |OrbitQuotientMap J C|`, with weight
polynomial in `b` (`orbitQuotientMap_le_semisimple_cover`). In a primitive `U ≤ S_w` of positive
degree, every nonabelian normal subgroup is transitive, and for nonabelian minimal normal `M` the
point stabilizer acting on the other `w - 1` points supplies such a cover
(`primitive_nonabelian_minimal_normal_cover`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- A polynomial in the exterior degree for lifts through a fixed
semisimple kernel. The constant records the actual kernel and quotient. -/
noncomputable def semisimpleCoverWeight {K : Type} [Group K]
    (Q : Type) [Group Q] [Finite Q] (D : DirectPowerDecomposition K) (b : ℕ) : ℕ :=
  (Nat.card {N : Subgroup K // N.Normal} *
    (1 + Nat.card (MulAut D.T))^D.n *
    Nat.card K ^ Group.rank Q) * (b+1)^(2*D.n)

/-- An epimorphism from a permutation comparison group suffices for the
semisimple fibre estimate. -/
theorem orbitQuotientMap_le_semisimple_cover {b v : ℕ} {U : Type}
    [Group U] [Finite U] (J : Subgroup (Perm (Fin b)))
    (M : Subgroup U) [M.Normal] (D : DirectPowerDecomposition M)
    (C : Subgroup (Perm (Fin v))) (p : C →* U ⧸ M) (hp : Function.Surjective p) :
    Nat.card (OrbitQuotientMap J U) ≤
      semisimpleCoverWeight (U ⧸ M) D b * Nat.card (OrbitQuotientMap J C) := by
  let Q := U ⧸ M
  let q := QuotientGroup.mk' M
  let A := Nat.card (MulAut D.T)
  have hker : q.ker = M := QuotientGroup.ker_mk' M
  let e := (MulEquiv.subgroupCongr hker).trans D.equiv
  have h := card_orbitQuotientMap_le_of_ker_mulEquiv_pi J (π := q) (QuotientGroup.mk'_surjective M)
    e (A := A) (fun _ => le_rfl)
  have hnormal : Nat.card {N : Subgroup q.ker // N.Normal} =
      Nat.card {N : Subgroup M // N.Normal} :=
    congrArg (fun K : Subgroup U => Nat.card {N : Subgroup K // N.Normal}) hker
  have hq : Nat.card (OrbitQuotientMap J U) ≤
      (Nat.card {N : Subgroup M // N.Normal} * (1+b*(b+1)*A)^D.n *
        Nat.card M ^ Group.rank Q) * Nat.card (OrbitQuotientMap J Q) := by
    simpa only [hnormal,hker,Nat.card_fin] using h
  have hbase : 1+b*(b+1)*A ≤ (1+A)*(b+1)^2 := by
    have hR : b*(b+1) ≤ (b+1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right (b+1) (Nat.le_succ b)
    have hOne : 1 ≤ (b+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos b))
    calc
      _ ≤ (b+1)^2 + (b+1)^2*A :=
        Nat.add_le_add hOne (Nat.mul_le_mul_right A hR)
      _ = _ := by ring
  have hweight : Nat.card {N : Subgroup M // N.Normal} *
      (1+b*(b+1)*A)^D.n * Nat.card M ^ Group.rank Q ≤
      semisimpleCoverWeight Q D b := by
    calc
      _ ≤ Nat.card {N : Subgroup M // N.Normal} * ((1+A)*(b+1)^2)^D.n *
          Nat.card M ^ Group.rank Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      _ = _ := by
        dsimp only [semisimpleCoverWeight,A]
        rw [mul_pow,← pow_mul]
        ring
  exact (hq.trans (Nat.mul_le_mul_right _ hweight)).trans
    (Nat.mul_le_mul_left _ (orbitQuotientMap_card_le_of_surjective J p hp))

/-- A nonabelian normal subgroup of a primitive permutation group acts
transitively on the points. -/
theorem primitive_nonabelian_normal_isPretransitive
    {w : ℕ} (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (M : Subgroup U) [M.Normal] (hnc : ¬ IsMulCommutative M) : IsPretransitive M (Fin w) := by
  let : IsPreprimitive U (Fin w) := hU
  have hfixed : fixedPoints M (Fin w) ≠ Set.univ := by
    intro h
    have hone (m : M) : m = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have hx : x ∈ fixedPoints M (Fin w) := by rw [h]; exact Set.mem_univ _
      exact (mem_fixedPoints.mp hx) m
    exact hnc ⟨⟨fun x y => by rw [hone x,one_mul,mul_one]⟩⟩
  exact IsQuasiPreprimitive.isPretransitive_of_normal hfixed

/-- The action of a point stabilizer on the other points covers the
quotient by a nonabelian minimal normal subgroup in a primitive action. -/
theorem primitive_nonabelian_minimal_normal_cover
    {w : ℕ} (hw : 0 < w) (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) :
    ∃ (D : DirectPowerDecomposition M)
      (C : Subgroup (Perm (Fin (w-1)))) (p : C →* U ⧸ M), Function.Surjective p ∧
        ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
          Nat.card (OrbitQuotientMap J U) ≤
            semisimpleCoverWeight (U ⧸ M) D b * Nat.card (OrbitQuotientMap J C) := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  let x : Fin w := ⟨0,hw⟩
  have hmatch (g : U) : ∃ m : M, ∀ y ∈ ({x} : Set (Fin w)), m • y = g • y := by
    obtain ⟨m,hm⟩ := MulAction.exists_smul_eq M x (g • x)
    refine ⟨m,?_⟩
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hm
  have hcover := quotient_has_fixing_comparator U M ({x} : Set (Fin w)) hmatch
  rw [Set.ncard_singleton] at hcover
  obtain ⟨C,p,hp⟩ := hcover
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  exact ⟨D,C,p,hp,fun _ J => orbitQuotientMap_le_semisimple_cover J M D C p hp⟩

/-- info: 'Erdos1162.orbitQuotientMap_le_semisimple_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbitQuotientMap_le_semisimple_cover

/-- info: 'Erdos1162.primitive_nonabelian_minimal_normal_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nonabelian_minimal_normal_cover

end Erdos1162
