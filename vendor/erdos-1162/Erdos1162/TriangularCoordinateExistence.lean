module

public import Erdos1162.CyclicBlockCoordinateExistence
public import Erdos1162.TriangularCoordinates

/-! Existence of triangular coordinates for transitive `2`-groups.

A transitive `2`-group `U` of permutations of a set `X` with `2 ^ n` points has triangular
coordinates with `n` coordinates. A central involution `c` of `U` gives cyclic block
coordinates `φ(i, a) = c^a t_i` of modulus `2`, indexed by the `2 ^ (n - 1)` orbits of `c`,
and the induced group on the orbits is again a transitive `2`-group. Its triangular
coordinates `ψ` on the orbits, followed by the coordinate `a` within the block, are
triangular coordinates for `U`: the block coordinates move as under the induced group,
the last coordinate changes by the displacement, which depends only on the block, and `c`
flips the last coordinate. -/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

namespace TriangularCoordinates

variable {X I : Type*} {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I) {n : ℕ}
  (Ψ : TriangularCoordinates C.blockPerm.range I n)

/-- The coordinates `(ψ(i), a)` of the point `φ(i, a)`: the triangular coordinates of the block
first and the coordinate within the block last. -/
private def snocCoordinateEquiv : X ≃ (Fin (n + 1) → ZMod 2) :=
  C.coordinateEquiv.symm.trans ((Equiv.prodComm I (ZMod 2)).trans
    (((Equiv.refl (ZMod 2)).prodCongr Ψ.coordinateEquiv).trans (Fin.snocEquiv fun _ => ZMod 2)))

/-- The first `n` coordinates of a point are the triangular coordinates of its block. -/
private theorem snocCoordinateEquiv_castSucc (x : X) (k : Fin n) :
    snocCoordinateEquiv C Ψ x k.castSucc = Ψ.coordinateEquiv (C.coordinateEquiv.symm x).1 k := by
  simp [snocCoordinateEquiv]

/-- The last coordinate of a point is its coordinate within the block. -/
private theorem snocCoordinateEquiv_last (x : X) :
    snocCoordinateEquiv C Ψ x (Fin.last n) = (C.coordinateEquiv.symm x).2 := by
  simp [snocCoordinateEquiv]

/-- The action formula for the action of `U` on `X`. -/
private theorem coordinateEquiv_symm_smul (u : U) (x : X) :
    C.coordinateEquiv.symm (u • x) =
      (C.blockPerm u (C.coordinateEquiv.symm x).1,
        (C.coordinateEquiv.symm x).2 + C.displacement u (C.coordinateEquiv.symm x).1) :=
  C.coordinateEquiv_symm_apply u x

/-- Triangular coordinates for `U` from cyclic block coordinates of modulus `2` whose free cyclic
symmetry lies in `U`, and triangular coordinates for the induced group on the blocks. -/
private def snoc (hc : C.cyclicSymmetry ∈ U) : TriangularCoordinates U X (n + 1) where
  coordinateEquiv := snocCoordinateEquiv C Ψ
  coordinateEquiv_smul_sub g k x x' h := by
    induction k using Fin.lastCases with
    | last =>
      -- the two points lie in the same block, so their displacements agree
      have hi : (C.coordinateEquiv.symm x).1 = (C.coordinateEquiv.symm x').1 := by
        refine Ψ.coordinateEquiv.injective (funext fun l => ?_)
        have hl := h l.castSucc (Fin.castSucc_lt_last l)
        rwa [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc] at hl
      rw [snocCoordinateEquiv_last, snocCoordinateEquiv_last, snocCoordinateEquiv_last,
        snocCoordinateEquiv_last, coordinateEquiv_symm_smul, coordinateEquiv_symm_smul,
        add_sub_cancel_left, add_sub_cancel_left, hi]
    | cast k =>
      rw [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc,
        snocCoordinateEquiv_castSucc, coordinateEquiv_symm_smul, coordinateEquiv_symm_smul]
      refine Ψ.coordinateEquiv_smul_sub ⟨C.blockPerm g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩ k
        fun l hl => ?_
      have hl' := h l.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hl)
      rwa [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc] at hl'
  exists_flip k := by
    induction k using Fin.lastCases with
    | last =>
      -- the free cyclic symmetry flips the last coordinate
      refine ⟨⟨C.cyclicSymmetry, hc⟩, fun x => ?_⟩
      have hcx : C.coordinateEquiv.symm (C.cyclicSymmetry x) =
          ((C.coordinateEquiv.symm x).1, (C.coordinateEquiv.symm x).2 + 1) := by
        rw [Equiv.symm_apply_eq, ← C.cyclicSymmetry_coordinateEquiv, Prod.mk.eta,
          Equiv.apply_symm_apply]
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.lastCases with
        | last => exact absurd hl (lt_irrefl _)
        | cast l =>
          change snocCoordinateEquiv C Ψ (C.cyclicSymmetry x) l.castSucc = _
          rw [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc, hcx]
      · change snocCoordinateEquiv C Ψ (C.cyclicSymmetry x) (Fin.last n) = _
        rw [snocCoordinateEquiv_last, snocCoordinateEquiv_last, hcx]
    | cast k =>
      -- an element of `U` inducing a flip of `k` on the blocks flips `k`
      obtain ⟨⟨σ, hσ⟩, hg⟩ := Ψ.exists_flip k
      obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hσ
      refine ⟨u, fun x => ⟨fun l hl => ?_, ?_⟩⟩
      · induction l using Fin.lastCases with
        | last => exact absurd hl (not_lt.mpr (Fin.castSucc_lt_last k).le)
        | cast l =>
          rw [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc, coordinateEquiv_symm_smul]
          exact (hg _).1 l (Fin.castSucc_lt_castSucc_iff.mp hl)
      · rw [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc, coordinateEquiv_symm_smul]
        exact (hg _).2

end TriangularCoordinates

/-- A transitive `2`-group `U` of permutations of a set `X` with `2 ^ n` points has triangular
coordinates on `X` with `n` coordinates. -/
theorem nonempty_triangularCoordinates {X : Type*} {U : Subgroup (Perm X)} {n : ℕ}
    (hX : Nat.card X = 2 ^ n) (hU : IsPretransitive U X) (hUp : IsPGroup 2 U) :
    Nonempty (TriangularCoordinates U X n) := by
  induction n generalizing X with
  | zero =>
    -- a single point has the empty coordinates
    obtain ⟨_, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.mp hX
    have : Unique X := uniqueOfSubsingleton x
    exact ⟨⟨Equiv.ofUnique X (Fin 0 → ZMod 2), fun _ k => k.elim0, fun k => k.elim0⟩⟩
  | succ n ih =>
    have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; positivity)
    obtain ⟨z, hz, hzp⟩ := exists_central_orderOf_eq_of_isPGroup (p := 2)
      (by rw [hX]; exact Nat.one_lt_two_pow (Nat.succ_ne_zero n)) hU hUp
    let C := CyclicBlockCoordinates.ofCenter hU hz hzp Quotient.out Quotient.out_eq'
    -- the orbits of `z` number `2 ^ n`, and `U` induces a transitive `2`-group on them
    have hI : Nat.card (orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X) = 2 ^ n := by
      have h := C.card_eq
      rw [hX, pow_succ] at h
      omega
    obtain ⟨Ψ⟩ := ih hI (C.isPretransitive_range_blockPerm hU)
      (hUp.of_surjective _ C.blockPerm.rangeRestrict_surjective)
    exact ⟨TriangularCoordinates.snoc C Ψ
      (by rw [CyclicBlockCoordinates.ofCenter_cyclicSymmetry]; exact z.2)⟩

end Erdos1162
