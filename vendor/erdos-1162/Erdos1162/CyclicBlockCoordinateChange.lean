module

public import Erdos1162.CyclicBlockCoordinates
import Mathlib.Tactic.Abel

/-!
# Change of cyclic block coordinates

Two changes of cyclic block coordinates `(c, t)` for a permutation group `U`:

* renumbering the blocks along a bijection `e : I ≃ J`, giving `(c, t ∘ e⁻¹)`; the block
  permutation map is conjugated by `e` and the displacement is renumbered;
* moving the base points to `t'_i = c^{s_i} t_i` for `s : I → ℤ/p`; the block permutation map
  is unchanged and the displacement changes by `s_i - s_{π(u)(i)}`.

Neither change moves the free cyclic symmetry or the block kernel.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

namespace CyclicBlockCoordinates

variable {X : Type*} {U : Subgroup (Perm X)} {p : ℕ} {I J : Type*}
  (C : CyclicBlockCoordinates U p I)

/-! ### Renumbering the blocks -/

/-- Renumbering the blocks along `e : I ≃ J`: the coordinates `(c, t ∘ e⁻¹)` indexed by `J`. -/
def reindex (e : I ≃ J) : CyclicBlockCoordinates U p J where
  coordinateEquiv := (e.symm.prodCongr (Equiv.refl _)).trans C.coordinateEquiv
  exists_apply_coordinateEquiv u hu :=
    ⟨fun j => e (C.blockPerm ⟨u, hu⟩ (e.symm j)), fun j => C.displacement ⟨u, hu⟩ (e.symm j),
      fun j a => by simpa using C.apply_coordinateEquiv ⟨u, hu⟩ (e.symm j) a⟩

/-- The renumbered coordinate bijection: `φ_J (j, a) = φ (e⁻¹ j, a)`. -/
theorem reindex_coordinateEquiv (e : I ≃ J) (j : J) (a : ZMod p) :
    (C.reindex e).coordinateEquiv (j, a) = C.coordinateEquiv (e.symm j, a) :=
  rfl

/-- The renumbered base points are `t ∘ e⁻¹`. -/
theorem reindex_basePoint (e : I ≃ J) (j : J) :
    (C.reindex e).basePoint j = C.basePoint (e.symm j) :=
  rfl

/-- Renumbering keeps the free cyclic symmetry. -/
theorem reindex_cyclicSymmetry (e : I ≃ J) :
    (C.reindex e).cyclicSymmetry = C.cyclicSymmetry := by
  ext x
  obtain ⟨⟨j, a⟩, rfl⟩ := (C.reindex e).coordinateEquiv.surjective x
  rw [cyclicSymmetry_coordinateEquiv, reindex_coordinateEquiv, reindex_coordinateEquiv,
    cyclicSymmetry_coordinateEquiv]

/-- The action formula in renumbered coordinates. -/
private theorem reindex_apply_coordinateEquiv (e : I ≃ J) (u : U) (j : J) (a : ZMod p) :
    (u : Perm X) ((C.reindex e).coordinateEquiv (j, a)) =
      (C.reindex e).coordinateEquiv
        (e (C.blockPerm u (e.symm j)), a + C.displacement u (e.symm j)) := by
  rw [reindex_coordinateEquiv, reindex_coordinateEquiv, Equiv.symm_apply_apply,
    apply_coordinateEquiv]

/-- The renumbered block permutation map is `π_J(u) = e π(u) e⁻¹`. -/
theorem reindex_blockPerm (e : I ≃ J) (u : U) :
    (C.reindex e).blockPerm u = e.permCongr (C.blockPerm u) := by
  ext j
  rw [((C.reindex e).apply_coordinateEquiv_eq_iff.mp (C.reindex_apply_coordinateEquiv e u j 0)).1,
    permCongr_apply]

/-- The renumbered displacement is `δ_J(u) = δ(u) ∘ e⁻¹`. -/
theorem reindex_displacement (e : I ≃ J) (u : U) :
    (C.reindex e).displacement u = C.displacement u ∘ e.symm := by
  funext j
  have h :=
    ((C.reindex e).apply_coordinateEquiv_eq_iff.mp (C.reindex_apply_coordinateEquiv e u j 0)).2
  rwa [zero_add, zero_add] at h

/-- `δ_J(u, e(i)) = δ(u, i)`. -/
theorem reindex_displacement_apply (e : I ≃ J) (u : U) (i : I) :
    (C.reindex e).displacement u (e i) = C.displacement u i := by
  rw [reindex_displacement, Function.comp_apply, Equiv.symm_apply_apply]

/-- Renumbering keeps the block kernel. -/
theorem reindex_blockKernel (e : I ≃ J) : (C.reindex e).blockKernel = C.blockKernel := by
  ext u
  simp only [mem_blockKernel, reindex_blockPerm, permCongr_apply]
  constructor
  · intro h i
    simpa using h (e i)
  · intro h j
    rw [h, Equiv.apply_symm_apply]

/-- The renumbered image is `π_J(U) = e π(U) e⁻¹`. -/
theorem reindex_range_blockPerm (e : I ≃ J) :
    (C.reindex e).blockPerm.range = C.blockPerm.range.map e.permCongrHom.toMonoidHom := by
  rw [← MonoidHom.range_comp]
  congr 1

/-- `π_J(U)` is transitive on `J` iff `π(U)` is transitive on `I`. -/
theorem isPretransitive_reindex_iff (e : I ≃ J) :
    IsPretransitive (C.reindex e).blockPerm.range J ↔ IsPretransitive C.blockPerm.range I := by
  simp only [isPretransitive_range_blockPerm_iff, reindex_blockPerm, permCongr_apply]
  constructor
  · intro h i i'
    obtain ⟨u, hu⟩ := h (e i) (e i')
    exact ⟨u, by simpa using hu⟩
  · intro h j j'
    obtain ⟨u, hu⟩ := h (e.symm j) (e.symm j')
    exact ⟨u, by rw [hu, Equiv.apply_symm_apply]⟩

/-! ### Moving the base points -/

/-- Moving the base points to `t'_i = c^{s_i} t_i`: the coordinate bijection becomes
`φ' (i, a) = φ (i, a + s_i)`. -/
def moveBasePoints (s : I → ZMod p) : CyclicBlockCoordinates U p I where
  coordinateEquiv :=
    (Equiv.prodShear (Equiv.refl I) fun i => Equiv.addRight (s i)).trans C.coordinateEquiv
  exists_apply_coordinateEquiv u hu :=
    ⟨C.blockPerm ⟨u, hu⟩, fun i => C.displacement ⟨u, hu⟩ i + s i - s (C.blockPerm ⟨u, hu⟩ i),
      fun i a => by
        show u (C.coordinateEquiv (i, a + s i)) =
          C.coordinateEquiv (C.blockPerm ⟨u, hu⟩ i,
            a + (C.displacement ⟨u, hu⟩ i + s i - s (C.blockPerm ⟨u, hu⟩ i)) +
              s (C.blockPerm ⟨u, hu⟩ i))
        rw [C.apply_coordinateEquiv ⟨u, hu⟩]
        congr 2
        abel⟩

/-- `φ' (i, a) = φ (i, a + s_i)`. -/
theorem moveBasePoints_coordinateEquiv (s : I → ZMod p) (i : I) (a : ZMod p) :
    (C.moveBasePoints s).coordinateEquiv (i, a) = C.coordinateEquiv (i, a + s i) :=
  rfl

/-- Moving the base points keeps the free cyclic symmetry. -/
theorem moveBasePoints_cyclicSymmetry (s : I → ZMod p) :
    (C.moveBasePoints s).cyclicSymmetry = C.cyclicSymmetry := by
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := (C.moveBasePoints s).coordinateEquiv.surjective x
  rw [cyclicSymmetry_coordinateEquiv, moveBasePoints_coordinateEquiv,
    moveBasePoints_coordinateEquiv, cyclicSymmetry_coordinateEquiv, add_right_comm]

/-- The moved base points are `t'_i = φ (i, s_i) = c^{s_i} t_i`. -/
theorem moveBasePoints_basePoint (s : I → ZMod p) (i : I) :
    (C.moveBasePoints s).basePoint i = (C.cyclicSymmetry ^ ((s i).cast : ℤ)) (C.basePoint i) := by
  rw [← coordinateEquiv_intCast, ZMod.intCast_zmod_cast]
  show C.coordinateEquiv (i, 0 + s i) = C.coordinateEquiv (i, s i)
  rw [zero_add]

/-- The action formula in coordinates with moved base points. -/
private theorem moveBasePoints_apply_coordinateEquiv (s : I → ZMod p) (u : U) (i : I)
    (a : ZMod p) :
    (u : Perm X) ((C.moveBasePoints s).coordinateEquiv (i, a)) =
      (C.moveBasePoints s).coordinateEquiv
        (C.blockPerm u i, a + (C.displacement u i + s i - s (C.blockPerm u i))) := by
  rw [moveBasePoints_coordinateEquiv, moveBasePoints_coordinateEquiv, apply_coordinateEquiv]
  congr 2
  abel

/-- Moving the base points does not change the block permutation map. -/
theorem moveBasePoints_blockPerm (s : I → ZMod p) :
    (C.moveBasePoints s).blockPerm = C.blockPerm := by
  ext u i
  exact ((C.moveBasePoints s).apply_coordinateEquiv_eq_iff.mp
    (C.moveBasePoints_apply_coordinateEquiv s u i 0)).1

/-- The displacement after moving the base points: `δ'(u, i) = δ(u, i) + s_i - s_{π(u)(i)}`. -/
theorem moveBasePoints_displacement (s : I → ZMod p) (u : U) (i : I) :
    (C.moveBasePoints s).displacement u i = C.displacement u i + s i - s (C.blockPerm u i) := by
  have h := ((C.moveBasePoints s).apply_coordinateEquiv_eq_iff.mp
    (C.moveBasePoints_apply_coordinateEquiv s u i 0)).2
  rwa [zero_add, zero_add] at h

/-- Moving the base points keeps the block kernel. -/
theorem moveBasePoints_blockKernel (s : I → ZMod p) :
    (C.moveBasePoints s).blockKernel = C.blockKernel := by
  rw [blockKernel, blockKernel, moveBasePoints_blockPerm]

/-- On the block kernel the displacement vector does not change. -/
theorem moveBasePoints_displacement_of_mem_blockKernel (s : I → ZMod p) {k : U}
    (hk : k ∈ C.blockKernel) : (C.moveBasePoints s).displacement k = C.displacement k := by
  funext i
  rw [moveBasePoints_displacement, C.mem_blockKernel.mp hk, add_sub_cancel_right]

end CyclicBlockCoordinates

end Erdos1162
