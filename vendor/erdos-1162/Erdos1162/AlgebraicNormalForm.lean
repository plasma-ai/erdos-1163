module

public import Erdos1162.BinaryDigitSets
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Pi

/-! The algebraic normal form of Boolean functions on `𝔽₂⁴`.

The functions `Fin 16 → ZMod 2` on the sixteen points of `𝔽₂⁴` are read either
as Boolean functions or as coefficient vectors of Boolean polynomials, indexed
by the monomials. The Möbius transform `M` sends a coefficient vector to the
function of its polynomial; it is its own inverse, so it also sends a function
to its algebraic normal form. In coefficient coordinates the translation by a
unit vector `e_i` becomes the derivative `∂_i = M ∘ (τ_i - 1) ∘ M`, which deletes
the variable `i` from each monomial containing it and kills the others, and the
pointwise product becomes the product `u ⋆ v = M(M u · M v)`, which takes unions
of monomials. A function depends only on the first `r` variables exactly when its
coefficients vanish at the indices `a ≥ 2 ^ r`. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

section Monomials

/-- The `j`-th coordinate function `x_j` on the sixteen points: it sends a point `y`
to its binary digit at `j`, that is to `1` if `j ∈ S(y)` and to `0` otherwise. -/
def coordinateFunction (j : Fin 4) : Fin 16 → ZMod 2 :=
  fun y => if j ∈ digitSet y then 1 else 0

/-- The monomial function `x^T` of a set `T` of variables: it is `1` at the points `y`
with `T ⊆ S(y)` and `0` elsewhere. -/
def monomialFunction (T : Finset (Fin 4)) : Fin 16 → ZMod 2 :=
  fun y => if T ⊆ digitSet y then 1 else 0

/-- The value of `x_j` at `y` is `1` if `j ∈ S(y)` and `0` otherwise. -/
theorem coordinateFunction_apply (j : Fin 4) (y : Fin 16) :
    coordinateFunction j y = if j ∈ digitSet y then 1 else 0 :=
  rfl

/-- The value of `x^T` at `y` is `1` if `T ⊆ S(y)` and `0` otherwise. -/
theorem monomialFunction_apply (T : Finset (Fin 4)) (y : Fin 16) :
    monomialFunction T y = if T ⊆ digitSet y then 1 else 0 :=
  rfl

/-- The product of two monomial functions is the monomial function of the union:
`x^T · x^U = x^{T ∪ U}`. -/
theorem monomialFunction_mul_monomialFunction (T U : Finset (Fin 4)) :
    monomialFunction T * monomialFunction U = monomialFunction (T ∪ U) := by
  funext y
  by_cases hT : T ⊆ digitSet y <;> by_cases hU : U ⊆ digitSet y <;>
    simp [monomialFunction_apply, Finset.union_subset_iff, hT, hU]

/-- The monomial function of a single variable is its coordinate function: `x^{{j}} = x_j`. -/
theorem monomialFunction_singleton (j : Fin 4) : monomialFunction {j} = coordinateFunction j := by
  funext y
  simp [monomialFunction_apply, coordinateFunction_apply]

/-- The monomial function of the empty set is the constant `1`. -/
theorem monomialFunction_empty : monomialFunction ∅ = 1 := by
  funext y
  simp [monomialFunction_apply]

/-- The monomial function `x^T` is the product of the coordinate functions `x_j`, `j ∈ T`. -/
theorem monomialFunction_eq_prod (T : Finset (Fin 4)) :
    monomialFunction T = ∏ j ∈ T, coordinateFunction j := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, monomialFunction_empty]
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, ← ih, ← monomialFunction_singleton,
      monomialFunction_mul_monomialFunction, Finset.insert_eq]

end Monomials

section Moebius

/-- The Möbius transform `M`, sending the coefficient vector `c` of the polynomial
`∑ b, c b x^{S(b)}` to the function it defines: `(M c)(y) = ∑ b, c b x^{S(b)}(y)`. -/
def moebiusTransform : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 where
  toFun c y := ∑ b, c b * monomialFunction (digitSet b) y
  map_add' c d := by
    funext y
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext y
    simp [Finset.mul_sum, mul_assoc]

/-- The Möbius transform evaluated at a point: `(M c)(y) = ∑ b, c b x^{S(b)}(y)`. -/
theorem moebiusTransform_apply (c : Fin 16 → ZMod 2) (y : Fin 16) :
    moebiusTransform c y = ∑ b, c b * monomialFunction (digitSet b) y :=
  rfl

/-- The Möbius transform evaluated at a point is the sum of the coefficients at the
indices whose digit sets lie in that of the point. -/
theorem moebiusTransform_apply_eq_sum_filter (c : Fin 16 → ZMod 2) (y : Fin 16) :
    moebiusTransform c y = ∑ b with digitSet b ⊆ digitSet y, c b := by
  simp [moebiusTransform_apply, monomialFunction_apply, Finset.sum_filter]

/-- The Möbius transform of `c` is the polynomial function `∑ b, c b • x^{S(b)}`. -/
theorem moebiusTransform_eq_sum (c : Fin 16 → ZMod 2) :
    moebiusTransform c = ∑ b, c b • monomialFunction (digitSet b) := by
  funext y
  simp [moebiusTransform_apply, Finset.sum_apply]

/-- The Möbius transform of the standard basis vector at `a` is the monomial function
`x^{S(a)}`. -/
theorem moebiusTransform_single (a : Fin 16) :
    moebiusTransform (Pi.single a 1) = monomialFunction (digitSet a) := by
  funext y
  simp [moebiusTransform_apply, Pi.single_apply]

/-- The entry of `M(x^{S(a)})` at `y` counts the sets between `S(a)` and `S(y)`, which is
odd exactly when `y = a`. -/
private theorem sum_monomialFunction_mul_monomialFunction :
    ∀ a y : Fin 16, ∑ b, monomialFunction (digitSet a) b * monomialFunction (digitSet b) y =
      if y = a then 1 else 0 := by
  decide +kernel

/-- The Möbius transform of the monomial function `x^{S(a)}` is the standard basis
vector at `a`. -/
theorem moebiusTransform_monomialFunction (a : Fin 16) :
    moebiusTransform (monomialFunction (digitSet a)) = Pi.single a 1 := by
  funext y
  rw [moebiusTransform_apply, sum_monomialFunction_mul_monomialFunction, Pi.single_apply]

/-- The Möbius transform composed with itself is the identity. -/
theorem moebiusTransform_comp_moebiusTransform :
    moebiusTransform ∘ₗ moebiusTransform = LinearMap.id := by
  ext a y
  simp [moebiusTransform_single, moebiusTransform_monomialFunction]

/-- The Möbius transform is its own inverse: `M (M f) = f`. -/
@[simp]
theorem moebiusTransform_moebiusTransform (f : Fin 16 → ZMod 2) :
    moebiusTransform (moebiusTransform f) = f :=
  LinearMap.congr_fun moebiusTransform_comp_moebiusTransform f

/-- The Möbius transform is an involution. -/
theorem moebiusTransform_involutive : Function.Involutive moebiusTransform :=
  moebiusTransform_moebiusTransform

/-- The Möbius transform as a linear equivalence, equal to its own inverse. -/
def moebiusEquiv : (Fin 16 → ZMod 2) ≃ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  LinearEquiv.ofInvolutive moebiusTransform moebiusTransform_involutive

/-- The linear equivalence `moebiusEquiv` is the Möbius transform. -/
@[simp]
theorem coe_moebiusEquiv : ⇑moebiusEquiv = moebiusTransform :=
  rfl

/-- The linear map underlying `moebiusEquiv` is the Möbius transform. -/
@[simp]
theorem moebiusEquiv_toLinearMap : moebiusEquiv.toLinearMap = moebiusTransform :=
  rfl

/-- The Möbius transform is its own inverse as a linear equivalence. -/
@[simp]
theorem moebiusEquiv_symm : moebiusEquiv.symm = moebiusEquiv :=
  LinearEquiv.ext fun f =>
    (LinearEquiv.symm_apply_eq moebiusEquiv).mpr (moebiusTransform_moebiusTransform f).symm

/-- A polynomial `∑ b, c b • x^{S(b)}` defines `f` iff `c = M f`: the coefficient vector of
`f` is `M f`. -/
theorem sum_smul_monomialFunction_eq_iff {f c : Fin 16 → ZMod 2} :
    ∑ b, c b • monomialFunction (digitSet b) = f ↔ c = moebiusTransform f := by
  rw [← moebiusTransform_eq_sum]
  constructor
  · rintro rfl
    rw [moebiusTransform_moebiusTransform]
  · rintro rfl
    rw [moebiusTransform_moebiusTransform]

/-- Every function is the function of exactly one polynomial `∑ b, c b • x^{S(b)}`,
namely the one with `c = M f`. -/
theorem existsUnique_sum_smul_monomialFunction_eq (f : Fin 16 → ZMod 2) :
    ∃! c : Fin 16 → ZMod 2, ∑ b, c b • monomialFunction (digitSet b) = f :=
  ⟨moebiusTransform f, sum_smul_monomialFunction_eq_iff.mpr rfl,
    fun _ hc => sum_smul_monomialFunction_eq_iff.mp hc⟩

end Moebius

section Derivative

/-- The translation operator `τ_i` on functions: `(τ_i f)(y) = f(y + e_i)`. -/
def translation (i : Fin 4) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) fun y => translate y i

/-- The translation operator by definition: `(τ_i f)(y) = f(y + e_i)`. -/
@[simp]
theorem translation_apply (i : Fin 4) (f : Fin 16 → ZMod 2) (y : Fin 16) :
    translation i f y = f (translate y i) :=
  rfl

/-- The derivative `∂_i = M ∘ (τ_i - 1) ∘ M` in direction `i` in coefficient
coordinates: the discrete derivative `f ↦ f(· + e_i) - f` read on coefficient vectors. -/
def derivative (i : Fin 4) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  moebiusTransform ∘ₗ (translation i - LinearMap.id) ∘ₗ moebiusTransform

/-- The discrete derivative of `x^T` at `y` in direction `i`, checked at every set, direction
and point. -/
private theorem monomialFunction_translate_sub :
    ∀ (T : Finset (Fin 4)) (i : Fin 4) (y : Fin 16),
      monomialFunction T (translate y i) - monomialFunction T y =
        if i ∈ T then monomialFunction (T.erase i) y else 0 := by
  decide +kernel

/-- The discrete derivative of a monomial function: `τ_i x^T - x^T` is `x^{T \ {i}}` if
`i ∈ T` and `0` otherwise. -/
theorem translation_monomialFunction_sub (i : Fin 4) (T : Finset (Fin 4)) :
    translation i (monomialFunction T) - monomialFunction T =
      if i ∈ T then monomialFunction (T.erase i) else 0 := by
  funext y
  rw [Pi.sub_apply, translation_apply, monomialFunction_translate_sub]
  split_ifs <;> rfl

/-- The derivative of a standard basis vector: `∂_i(1_a)` is `1_{a \ i}` if `i ∈ S(a)` and
`0` otherwise. -/
theorem derivative_single (i : Fin 4) (a : Fin 16) :
    derivative i (Pi.single a 1) = if i ∈ digitSet a then Pi.single (digitErase a i) 1 else 0 := by
  rw [derivative, LinearMap.comp_apply, LinearMap.comp_apply, moebiusTransform_single,
    LinearMap.sub_apply, LinearMap.id_apply, translation_monomialFunction_sub]
  split_ifs
  · rw [← digitSet_digitErase, moebiusTransform_monomialFunction]
  · exact map_zero _

/-- The entries of `∂_i(1_a)` rewritten as a function of the position, checked at every
direction and pair of indices. -/
private theorem derivative_single_apply :
    ∀ (i : Fin 4) (a b : Fin 16),
      (if i ∈ digitSet a then (if b = digitErase a i then (1 : ZMod 2) else 0) else 0) =
        if i ∈ digitSet b then 0 else if translate b i = a then 1 else 0 := by
  decide +kernel

/-- The derivative in coefficient coordinates: `(∂_i v)_b` is `v_{b + e_i}` if `i ∉ S(b)`
and `0` if `i ∈ S(b)`. -/
theorem derivative_apply (i : Fin 4) (v : Fin 16 → ZMod 2) (b : Fin 16) :
    derivative i v b = if i ∈ digitSet b then 0 else v (translate b i) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, derivative_single,
    ite_apply, Pi.single_apply, Pi.zero_apply, derivative_single_apply]
  by_cases h : i ∈ digitSet b <;> simp [h]

/-- If `i ∈ S(a)`, the entry of `∂_i v` at `a \ i` is the entry of `v` at `a`. -/
theorem derivative_apply_digitErase {i : Fin 4} {a : Fin 16} (h : i ∈ digitSet a)
    (v : Fin 16 → ZMod 2) : derivative i v (digitErase a i) = v a := by
  rw [derivative_apply, ite_eq_right (notMem_digitSet_digitErase a i), translate_digitErase h]

/-- The derivative is the conjugate of `τ_i - 1` by the Möbius transform. -/
theorem derivative_eq (i : Fin 4) :
    derivative i = moebiusTransform ∘ₗ (translation i - LinearMap.id) ∘ₗ moebiusTransform :=
  rfl

/-- The Möbius transform intertwines the derivative with the discrete derivative:
`M ∘ ∂_i = (τ_i - 1) ∘ M`. -/
theorem moebiusTransform_comp_derivative (i : Fin 4) :
    moebiusTransform ∘ₗ derivative i = (translation i - LinearMap.id) ∘ₗ moebiusTransform := by
  rw [derivative, ← LinearMap.comp_assoc, moebiusTransform_comp_moebiusTransform,
    LinearMap.id_comp]

/-- The function of `∂_i v` is the discrete derivative of the function of `v`:
`M(∂_i v) = τ_i(M v) - M v`. -/
theorem moebiusTransform_derivative (i : Fin 4) (v : Fin 16 → ZMod 2) :
    moebiusTransform (derivative i v) = translation i (moebiusTransform v) - moebiusTransform v :=
  LinearMap.congr_fun (moebiusTransform_comp_derivative i) v

end Derivative

section Product

/-- Multiplication `μ_b` by the monomial `x^{S(b)}` in coefficient coordinates:
`μ_b(v) = M(x^{S(b)} · M(v))`. -/
def monomialMul (b : Fin 16) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  moebiusTransform ∘ₗ LinearMap.mulLeft (ZMod 2) (monomialFunction (digitSet b)) ∘ₗ moebiusTransform

/-- The product `u ⋆ v = M(M(u) · M(v))` in coefficient coordinates, as a bilinear map: the
coefficient vector of the product of the two polynomials after the reduction `x_j² = x_j`. -/
def coeffMul : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  ((LinearMap.mul (ZMod 2) (Fin 16 → ZMod 2)).compl₁₂ moebiusTransform moebiusTransform).compr₂
    moebiusTransform

/-- Multiplication by a monomial by definition: `μ_b(v) = M(x^{S(b)} · M(v))`. -/
theorem monomialMul_apply (b : Fin 16) (v : Fin 16 → ZMod 2) :
    monomialMul b v = moebiusTransform (monomialFunction (digitSet b) * moebiusTransform v) :=
  rfl

/-- The product in coefficient coordinates by definition: `u ⋆ v = M(M(u) · M(v))`. -/
theorem coeffMul_apply (u v : Fin 16 → ZMod 2) :
    coeffMul u v = moebiusTransform (moebiusTransform u * moebiusTransform v) :=
  rfl

/-- Multiplying the basis vector `1_a` by the monomial with index `b` gives `1_{a ∪ b}`. -/
theorem monomialMul_single (a b : Fin 16) :
    monomialMul b (Pi.single a 1) = Pi.single (digitUnion a b) 1 := by
  rw [monomialMul_apply, moebiusTransform_single, monomialFunction_mul_monomialFunction,
    Finset.union_comm, ← digitSet_digitUnion, moebiusTransform_monomialFunction]

/-- The product of two basis vectors: `1_a ⋆ 1_b = 1_{a ∪ b}`. -/
theorem coeffMul_single_single (a b : Fin 16) :
    coeffMul (Pi.single a 1) (Pi.single b 1) = Pi.single (digitUnion a b) 1 := by
  rw [coeffMul_apply, moebiusTransform_single, moebiusTransform_single,
    monomialFunction_mul_monomialFunction, ← digitSet_digitUnion, moebiusTransform_monomialFunction]

/-- The product in coefficient coordinates is commutative. -/
theorem coeffMul_comm (u v : Fin 16 → ZMod 2) : coeffMul u v = coeffMul v u := by
  rw [coeffMul_apply, coeffMul_apply, mul_comm]

/-- Multiplication by the monomial with index `b` is the product with `1_b`:
`μ_b(v) = 1_b ⋆ v`. -/
theorem monomialMul_eq_coeffMul (b : Fin 16) (v : Fin 16 → ZMod 2) :
    monomialMul b v = coeffMul (Pi.single b 1) v := by
  rw [monomialMul_apply, coeffMul_apply, moebiusTransform_single]

/-- The function of a product is the product of the functions: `M(u ⋆ v) = M(u) · M(v)`. -/
theorem moebiusTransform_coeffMul (u v : Fin 16 → ZMod 2) :
    moebiusTransform (coeffMul u v) = moebiusTransform u * moebiusTransform v := by
  rw [coeffMul_apply, moebiusTransform_moebiusTransform]

/-- The function of `μ_b(v)` is `x^{S(b)}` times the function of `v`. -/
theorem moebiusTransform_monomialMul (b : Fin 16) (v : Fin 16 → ZMod 2) :
    moebiusTransform (monomialMul b v) = monomialFunction (digitSet b) * moebiusTransform v := by
  rw [monomialMul_apply, moebiusTransform_moebiusTransform]

/-- The entries of a product: `(u ⋆ v)_c` is the sum of `u_i v_j` over the pairs with
`i ∪ j = c`. -/
theorem coeffMul_apply_eq_sum (u v : Fin 16 → ZMod 2) (c : Fin 16) :
    coeffMul u v c = ∑ i, ∑ j, if digitUnion i j = c then u i * v j else 0 := by
  conv_lhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, coeffMul_single_single, Pi.single_apply, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : digitUnion i j = c
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

end Product

section Dependence

/-- A function on the sixteen points depends only on the first `r` variables: it takes
equal values at any two points `y, y'` with `x_j(y) = x_j(y')` for every `j < r`. -/
def DependsOnFirstVariables (r : ℕ) (f : Fin 16 → ZMod 2) : Prop :=
  ∀ y y' : Fin 16,
    (∀ j : Fin 4, j.val < r → coordinateFunction j y = coordinateFunction j y') → f y = f y'

/-- Two points have the same coordinate `x_j` iff `j` lies in both digit sets or in neither. -/
private theorem coordinateFunction_eq_coordinateFunction_iff {j : Fin 4} {y y' : Fin 16} :
    coordinateFunction j y = coordinateFunction j y' ↔ (j ∈ digitSet y ↔ j ∈ digitSet y') := by
  by_cases h : j ∈ digitSet y <;> by_cases h' : j ∈ digitSet y' <;>
    simp [coordinateFunction_apply, h, h']

/-- A function depends only on the first `r` variables iff its coefficients `(M f)_a` vanish
at every index `a ≥ 2 ^ r`, that is at every monomial involving a variable `j ≥ r`. -/
theorem dependsOnFirstVariables_iff {r : ℕ} {f : Fin 16 → ZMod 2} :
    DependsOnFirstVariables r f ↔ ∀ a : Fin 16, 2 ^ r ≤ a.val → moebiusTransform f a = 0 := by
  constructor
  · intro h a ha
    obtain ⟨i, hi, hir⟩ : ∃ i ∈ digitSet a, r ≤ i.val := by
      by_contra hcon
      push Not at hcon
      exact absurd ((val_lt_two_pow_iff a r).mpr hcon) (not_lt.mpr ha)
    have htr : translation i f = f := by
      funext y
      refine h _ _ fun j hj => coordinateFunction_eq_coordinateFunction_iff.mpr ?_
      exact mem_digitSet_translate_of_ne fun hji => by subst hji; omega
    have hd : derivative i (moebiusTransform f) = 0 := by
      rw [derivative, LinearMap.comp_apply, LinearMap.comp_apply, moebiusTransform_moebiusTransform,
        LinearMap.sub_apply, htr, LinearMap.id_apply, sub_self, map_zero]
    rw [← derivative_apply_digitErase hi (moebiusTransform f), hd, Pi.zero_apply]
  · intro h y y' hyy'
    rw [← moebiusTransform_moebiusTransform f, moebiusTransform_apply, moebiusTransform_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_or_ge b.val (2 ^ r) with hb | hb
    · have hmem (j : Fin 4) (hj : j ∈ digitSet b) : j ∈ digitSet y ↔ j ∈ digitSet y' :=
        coordinateFunction_eq_coordinateFunction_iff.mp
          (hyy' j ((val_lt_two_pow_iff b r).mp hb j hj))
      have hsub : digitSet b ⊆ digitSet y ↔ digitSet b ⊆ digitSet y' :=
        ⟨fun hs _ hj => (hmem _ hj).mp (hs hj), fun hs _ hj => (hmem _ hj).mpr (hs hj)⟩
      rw [monomialFunction_apply, monomialFunction_apply, if_congr hsub rfl rfl]
    · rw [h b hb, zero_mul, zero_mul]

/-- A monomial function `x^{S(a)}` with `a < 2 ^ r` depends only on the first `r` variables. -/
theorem dependsOnFirstVariables_monomialFunction {r : ℕ} {a : Fin 16} (h : a.val < 2 ^ r) :
    DependsOnFirstVariables r (monomialFunction (digitSet a)) := by
  rw [dependsOnFirstVariables_iff, moebiusTransform_monomialFunction]
  intro b hb
  rw [Pi.single_apply, ite_eq_right]
  rintro rfl
  omega

/-- The product of two functions depending only on the first `r` variables depends only on
them. -/
theorem DependsOnFirstVariables.mul {r : ℕ} {f g : Fin 16 → ZMod 2}
    (hf : DependsOnFirstVariables r f) (hg : DependsOnFirstVariables r g) :
    DependsOnFirstVariables r (f * g) :=
  fun y y' h => by rw [Pi.mul_apply, Pi.mul_apply, hf y y' h, hg y y' h]

/-- The sum of two functions depending only on the first `r` variables depends only on
them. -/
theorem DependsOnFirstVariables.add {r : ℕ} {f g : Fin 16 → ZMod 2}
    (hf : DependsOnFirstVariables r f) (hg : DependsOnFirstVariables r g) :
    DependsOnFirstVariables r (f + g) :=
  fun y y' h => by rw [Pi.add_apply, Pi.add_apply, hf y y' h, hg y y' h]

/-- The difference of two functions depending only on the first `r` variables depends only
on them. -/
theorem DependsOnFirstVariables.sub {r : ℕ} {f g : Fin 16 → ZMod 2}
    (hf : DependsOnFirstVariables r f) (hg : DependsOnFirstVariables r g) :
    DependsOnFirstVariables r (f - g) :=
  fun y y' h => by rw [Pi.sub_apply, Pi.sub_apply, hf y y' h, hg y y' h]

end Dependence

end Erdos1162.AlgebraicNormalForm
