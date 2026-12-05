module

public import Erdos1162.AlgebraicNormalForm
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.End

/-! Triangular coordinates.

Triangular coordinates for a group `G` acting on a set `X` are a bijection
`φ : X ≃ 𝔽₂ⁿ` such that every element of `G` changes each coordinate by an amount
depending only on the earlier coordinates, and every coordinate can be flipped by an
element of `G` that fixes the earlier ones. Through `φ` every element of `G` becomes a
permutation `v ↦ (v_k + c_k(v_0, …, v_{k-1}))_k` of `𝔽₂ⁿ`, which is Kaloujnine's
description of a Sylow `2`-subgroup of `Sym(𝔽₂ⁿ)`; coordinate `0` is the coarsest level
of the corresponding chain of block systems and coordinate `n - 1` the finest.

On the sixteen points of `𝔽₂⁴` a permutation is triangular when the change of each
coordinate `x_k` depends only on the first `k` variables, and it is a lower-fixing flip
of `k` when it fixes `x_0, …, x_{k-1}` and adds `1` to `x_k`. With four coordinates, the
label map `λ : X ≃ Fin 16` sends a point to the point of `𝔽₂⁴` with the same
coordinates, and the label permutation of `g` is `σ_g = λ ∘ g ∘ λ⁻¹`. Every label
permutation is triangular, and for every variable `k` some label permutation is a
lower-fixing flip of `k`. -/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- Triangular coordinates with `n` coordinates for a group `G` acting on `X`: a bijection
`φ : X ≃ 𝔽₂ⁿ` such that the change `φ(g x)_k - φ(x)_k` of each coordinate depends only on the
earlier coordinates of `x`, and every coordinate can be flipped by an element of `G` fixing the
earlier ones. -/
structure TriangularCoordinates (G X : Type*) [Group G] [MulAction G X] (n : ℕ) where
  /-- The coordinate bijection `φ : X ≃ 𝔽₂ⁿ`. -/
  coordinateEquiv : X ≃ (Fin n → ZMod 2)
  /-- The change of a coordinate depends only on the earlier coordinates: if `x` and `x'` have
  the same coordinates `l < k`, then `φ(g x)_k - φ(x)_k = φ(g x')_k - φ(x')_k`. -/
  coordinateEquiv_smul_sub (g : G) (k : Fin n) {x x' : X} :
    (∀ l < k, coordinateEquiv x l = coordinateEquiv x' l) →
      coordinateEquiv (g • x) k - coordinateEquiv x k =
        coordinateEquiv (g • x') k - coordinateEquiv x' k
  /-- Every coordinate can be flipped without moving the earlier ones: for every `k` some `g ∈ G`
  fixes the coordinates `l < k` of every point and adds `1` to its coordinate `k`. -/
  exists_flip (k : Fin n) : ∃ g : G, ∀ x : X,
    (∀ l < k, coordinateEquiv (g • x) l = coordinateEquiv x l) ∧
      coordinateEquiv (g • x) k = coordinateEquiv x k + 1

namespace AlgebraicNormalForm

section Points

/-- The point of `𝔽₂⁴` with coordinates `v`: the index whose digit set is `{j | v j = 1}`, so
that `x_j` of it is `v j`. The inverse sends a point `y` to its coordinates `(x_j(y))_j`. -/
def pointEquiv : (Fin 4 → ZMod 2) ≃ Fin 16 where
  toFun v := ofDigitSet (Finset.univ.filter fun j => v j = 1)
  invFun y j := coordinateFunction j y
  left_inv v := by
    funext j
    simp only [coordinateFunction_apply, digitSet_ofDigitSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    generalize v j = t
    revert t
    decide +kernel
  right_inv y := by
    revert y
    decide +kernel

/-- The coordinates of the point with coordinates `v` are `v`: `x_j(pointEquiv v) = v j`. -/
@[simp]
theorem coordinateFunction_pointEquiv (v : Fin 4 → ZMod 2) (j : Fin 4) :
    coordinateFunction j (pointEquiv v) = v j :=
  congrFun (pointEquiv.symm_apply_apply v) j

/-- The inverse of `pointEquiv` sends a point to its coordinates. -/
@[simp]
theorem pointEquiv_symm_apply (y : Fin 16) (j : Fin 4) :
    pointEquiv.symm y j = coordinateFunction j y :=
  rfl

/-- As an integer, the point with coordinates `v` is `∑ j, v_j 2 ^ j`. -/
theorem val_pointEquiv (v : Fin 4 → ZMod 2) :
    (pointEquiv v).val = ∑ j, (v j).val * 2 ^ j.val := by
  change ∑ j ∈ Finset.univ.filter (fun j => v j = 1), 2 ^ j.val = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain h | h : v j = 0 ∨ v j = 1 := by
    generalize v j = t
    revert t
    decide +kernel
  · rw [h, ite_eq_right (by decide), ZMod.val_zero, zero_mul]
  · rw [h, ite_eq_left rfl, ZMod.val_one, one_mul]

end Points

section Triangular

/-- A permutation `σ` of the sixteen points is triangular when, for every variable `k`, the change
`y ↦ x_k(σ(y)) - x_k(y)` of the `k`-th coordinate depends only on the first `k` variables. -/
def IsTriangular (σ : Perm (Fin 16)) : Prop :=
  ∀ k : Fin 4,
    DependsOnFirstVariables k.val fun y => coordinateFunction k (σ y) - coordinateFunction k y

/-- A permutation `σ` of the sixteen points is a lower-fixing flip of `k` when, at every point,
it fixes the coordinates `x_l` with `l < k` and adds `1` to `x_k`. It says nothing about the
coordinates above `k`. -/
structure IsLowerFixingFlip (σ : Perm (Fin 16)) (k : Fin 4) : Prop where
  /-- `σ` fixes the coordinates below `k`: `x_l(σ(y)) = x_l(y)` for `l < k`. -/
  coordinateFunction_apply_of_lt : ∀ l < k, ∀ y, coordinateFunction l (σ y) = coordinateFunction l y
  /-- `σ` flips the coordinate `k`: `x_k(σ(y)) = x_k(y) + 1`. -/
  coordinateFunction_apply_self : ∀ y, coordinateFunction k (σ y) = coordinateFunction k y + 1

/-- A triangular permutation keeps a function of the first `r` variables a function of the
first `r` variables: if `f` depends only on them, so does `f ∘ σ`. -/
theorem IsTriangular.dependsOnFirstVariables_comp {σ : Perm (Fin 16)} (hσ : IsTriangular σ)
    {r : ℕ} {f : Fin 16 → ZMod 2} (hf : DependsOnFirstVariables r f) :
    DependsOnFirstVariables r (f ∘ σ) := by
  intro y y' h
  refine hf _ _ fun j hj => ?_
  have hj' := hσ j y y' fun l hl => h l (hl.trans hj)
  dsimp only at hj'
  rwa [h j hj, sub_left_inj] at hj'

/-- A lower-fixing flip of `k` fixes every function of the first `k` variables: `f ∘ σ = f`. -/
theorem IsLowerFixingFlip.comp_eq {σ : Perm (Fin 16)} {k : Fin 4} (hσ : IsLowerFixingFlip σ k)
    {f : Fin 16 → ZMod 2} (hf : DependsOnFirstVariables k.val f) : f ∘ σ = f :=
  funext fun y => hf (σ y) y fun l hl => hσ.coordinateFunction_apply_of_lt l hl y

/-- The translation `y ↦ y + e_i` as a permutation of the sixteen points. -/
def translatePerm (i : Fin 4) : Perm (Fin 16) :=
  Function.Involutive.toPerm (fun y => translate y i) (translate_involutive i)

/-- The translation permutation sends `y` to `y + e_i`. -/
@[simp]
theorem translatePerm_apply (i : Fin 4) (y : Fin 16) : translatePerm i y = translate y i :=
  rfl

/-- Translation by `e_i` changes the coordinate `x_k` by `1` if `k = i` and by `0` otherwise,
checked at every pair of variables and every point. -/
private theorem coordinateFunction_translate_sub :
    ∀ (k i : Fin 4) (y : Fin 16),
      coordinateFunction k (translate y i) - coordinateFunction k y = if k = i then 1 else 0 := by
  decide +kernel

/-- The translation by `e_i` is a triangular permutation. -/
theorem isTriangular_translatePerm (i : Fin 4) : IsTriangular (translatePerm i) := by
  intro k y y' _
  simp only [translatePerm_apply, coordinateFunction_translate_sub]

/-- The translation by `e_i` is a lower-fixing flip of `i`. -/
theorem isLowerFixingFlip_translatePerm (i : Fin 4) : IsLowerFixingFlip (translatePerm i) i where
  coordinateFunction_apply_of_lt l hl y := by
    rw [← sub_eq_zero, translatePerm_apply, coordinateFunction_translate_sub, ite_eq_right hl.ne]
  coordinateFunction_apply_self y := by
    rw [← sub_eq_iff_eq_add', translatePerm_apply, coordinateFunction_translate_sub,
      ite_eq_left rfl]

end Triangular

end AlgebraicNormalForm

namespace TriangularCoordinates

open AlgebraicNormalForm

variable {G X : Type*} [Group G] [MulAction G X] (Φ : TriangularCoordinates G X 4)

/-- The label map `λ : X ≃ Fin 16` of triangular coordinates with four coordinates: `λ(x)` is the
point whose coordinates are those of `φ(x)`, so `x_j(λ(x)) = φ(x)_j`. -/
def labelEquiv : X ≃ Fin 16 :=
  Φ.coordinateEquiv.trans pointEquiv

/-- The defining formula of the label map: `x_j(λ(x)) = φ(x)_j`. -/
@[simp]
theorem coordinateFunction_labelEquiv (x : X) (j : Fin 4) :
    coordinateFunction j (Φ.labelEquiv x) = Φ.coordinateEquiv x j :=
  coordinateFunction_pointEquiv _ j

/-- As an integer, the label of `x` is `λ(x) = ∑ j, φ(x)_j 2 ^ j`. -/
theorem val_labelEquiv (x : X) :
    (Φ.labelEquiv x).val = ∑ j, (Φ.coordinateEquiv x j).val * 2 ^ j.val :=
  val_pointEquiv _

/-- The label permutations `σ_g = λ ∘ g ∘ λ⁻¹` of the sixteen points, as a homomorphism from `G`
to the permutations of the sixteen points. -/
def labelPerm : G →* Perm (Fin 16) :=
  Φ.labelEquiv.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)

/-- The defining formula of the label permutations: `σ_g(y) = λ(g λ⁻¹(y))`. -/
theorem labelPerm_apply (g : G) (y : Fin 16) :
    Φ.labelPerm g y = Φ.labelEquiv (g • Φ.labelEquiv.symm y) :=
  rfl

/-- The evaluation formula: `λ(g x) = σ_g(λ(x))`. -/
theorem labelEquiv_smul (g : G) (x : X) :
    Φ.labelEquiv (g • x) = Φ.labelPerm g (Φ.labelEquiv x) := by
  rw [labelPerm_apply, Equiv.symm_apply_apply]

/-- The evaluation formula through the inverse of the label map: `λ⁻¹(σ_g(y)) = g λ⁻¹(y)`. -/
theorem labelEquiv_symm_labelPerm (g : G) (y : Fin 16) :
    Φ.labelEquiv.symm (Φ.labelPerm g y) = g • Φ.labelEquiv.symm y := by
  rw [labelPerm_apply, Equiv.symm_apply_apply]

/-- For every variable `k`, some label permutation is a lower-fixing flip of `k`. -/
theorem exists_isLowerFixingFlip_labelPerm (k : Fin 4) :
    ∃ g : G, IsLowerFixingFlip (Φ.labelPerm g) k := by
  -- the coordinates of a point `y` are those of `φ(λ⁻¹(y))`
  have hcoord (y : Fin 16) (j : Fin 4) :
      coordinateFunction j y = Φ.coordinateEquiv (Φ.labelEquiv.symm y) j := by
    rw [← coordinateFunction_labelEquiv, Equiv.apply_symm_apply]
  -- the flip of `k` for `φ`, read at `λ⁻¹(y)` with `λ⁻¹(σ_g(y)) = g λ⁻¹(y)`
  obtain ⟨g, hg⟩ := Φ.exists_flip k
  refine ⟨g, fun l hl y => ?_, fun y => ?_⟩
  · rw [hcoord, hcoord, labelEquiv_symm_labelPerm]
    exact (hg (Φ.labelEquiv.symm y)).1 l hl
  · rw [hcoord, hcoord, labelEquiv_symm_labelPerm]
    exact (hg (Φ.labelEquiv.symm y)).2

/-- Every label permutation is a triangular permutation of the sixteen points. -/
theorem isTriangular_labelPerm (g : G) : IsTriangular (Φ.labelPerm g) := by
  intro k y y' h
  obtain ⟨x, rfl⟩ := Φ.labelEquiv.surjective y
  obtain ⟨x', rfl⟩ := Φ.labelEquiv.surjective y'
  simp only [← labelEquiv_smul, coordinateFunction_labelEquiv]
  refine Φ.coordinateEquiv_smul_sub g k fun l hl => ?_
  simpa only [coordinateFunction_labelEquiv] using h l hl

end TriangularCoordinates

end Erdos1162
