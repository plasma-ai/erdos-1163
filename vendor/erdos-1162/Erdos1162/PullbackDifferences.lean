module

public import Erdos1162.LeadingMonomials
public import Erdos1162.TriangularCoordinates

/-! Pullback differences of permutations of the sixteen points.

A permutation `σ` of the sixteen points of `𝔽₂⁴` acts on Boolean functions by the
pullback `σ^* f = f ∘ σ`. Its pullback difference in coefficient coordinates is
`D_σ = M ∘ (σ^* - 1) ∘ M`; for the translation by `e_i` it is the derivative `∂_i`.
A triangular permutation that is a lower-fixing flip of a variable `i` deletes `i`
from a leading monomial containing it, as the derivative `∂_i` does.

The shear `θ` adds `x_3` to `x_0`. Its pullback difference is `μ_{e_3} ∘ ∂_0`, so it
moves a leading monomial `a` with `0 ∈ S(a)` and `3 ∉ S(a)` to the shear target `t(a)`,
the index with digit set `(S(a) \ {0}) ∪ {3}`. -/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.AlgebraicNormalForm

section PullbackDifference

/-- The pullback difference `D_σ = M ∘ (σ^* - 1) ∘ M` of a permutation `σ` of the sixteen points
in coefficient coordinates, where `σ^* f = f ∘ σ`: `D_σ c` is the coefficient vector of the
function `y ↦ f(σ(y)) - f(y)` for `f = M c`. -/
def pullbackDifference (σ : Perm (Fin 16)) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  moebiusTransform ∘ₗ (LinearMap.funLeft (ZMod 2) (ZMod 2) σ - LinearMap.id) ∘ₗ moebiusTransform

/-- The pullback difference is the conjugate of `σ^* - 1` by the Möbius transform. -/
theorem pullbackDifference_eq (σ : Perm (Fin 16)) :
    pullbackDifference σ =
      moebiusTransform ∘ₗ (LinearMap.funLeft (ZMod 2) (ZMod 2) σ - LinearMap.id) ∘ₗ
        moebiusTransform :=
  rfl

/-- The pullback difference of `c` is the coefficient vector of `y ↦ f(σ(y)) - f(y)` for
`f = M c`. -/
theorem pullbackDifference_apply (σ : Perm (Fin 16)) (c : Fin 16 → ZMod 2) :
    pullbackDifference σ c =
      moebiusTransform fun y => moebiusTransform c (σ y) - moebiusTransform c y :=
  rfl

/-- The function of `D_σ c` is `y ↦ f(σ(y)) - f(y)` for the function `f = M c` of `c`. -/
theorem moebiusTransform_pullbackDifference (σ : Perm (Fin 16)) (c : Fin 16 → ZMod 2) :
    moebiusTransform (pullbackDifference σ c) =
      fun y => moebiusTransform c (σ y) - moebiusTransform c y := by
  rw [pullbackDifference_apply, moebiusTransform_moebiusTransform]

/-- The pullback difference of the translation by `e_i` is the derivative `∂_i`. -/
theorem pullbackDifference_translatePerm (i : Fin 4) :
    pullbackDifference (translatePerm i) = derivative i :=
  rfl

end PullbackDifference

section Lowering

/-- Erasing `m` from a point sets `x_m` to `0` and keeps the other coordinates; checked at every
pair of variables and every point. -/
private theorem coordinateFunction_digitErase :
    ∀ (j m : Fin 4) (y : Fin 16),
      coordinateFunction j (digitErase y m) = if j = m then 0 else coordinateFunction j y := by
  decide +kernel

/-- Translating by `e_m` erases `m` from a point containing it, checked at every point and
variable. -/
private theorem translate_eq_digitErase :
    ∀ (y : Fin 16) (m : Fin 4), m ∈ digitSet y → translate y m = digitErase y m := by
  decide +kernel

/-- For `m ∈ S(a)` and `i ≠ m`, the monomial `x_m` is disjoint from `(a \ m) \ i`, and adding it
back gives `a \ i`; checked at every index and pair of variables. -/
private theorem digitUnion_digitErase_digitErase :
    ∀ (a : Fin 16) (m i : Fin 4), m ∈ digitSet a → m ≠ i →
      Disjoint (digitSet (ofDigitSet {m})) (digitSet (digitErase (digitErase a m) i)) ∧
        digitUnion (digitErase (digitErase a m) i) (ofDigitSet {m}) = digitErase a i := by
  decide +kernel

/-- `f = x_m g + h` for `g = τ_m f - f` and `h(y) = f(y \ m)`, the value of `f` with `x_m`
set to `0`. -/
private theorem eq_coordinateFunction_mul_add (f : Fin 16 → ZMod 2) (m : Fin 4) :
    f = coordinateFunction m * (translation m f - f) + fun y => f (digitErase y m) := by
  funext y
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, translation_apply, coordinateFunction_apply]
  by_cases hm : m ∈ digitSet y
  · rw [ite_eq_left hm, translate_eq_digitErase y m hm]
    generalize f y = s
    generalize f (digitErase y m) = t
    revert s t
    decide +kernel
  · rw [ite_eq_right hm, digitErase_of_notMem hm, zero_mul, zero_add]

/-- The induction behind `isLeadingPosition_pullbackDifference`, on a bound `2 ^ r` for the
leading monomial, that is on its largest variable. -/
private theorem isLeadingPosition_pullbackDifference_of_lt {σ : Perm (Fin 16)} {i : Fin 4}
    (hσ : IsTriangular σ) (hflip : IsLowerFixingFlip σ i) (r : ℕ) :
    ∀ {c : Fin 16 → ZMod 2} {a : Fin 16}, a.val < 2 ^ r → IsLeadingPosition c a →
      i ∈ digitSet a → IsLeadingPosition (pullbackDifference σ c) (digitErase a i) := by
  induction r with
  | zero =>
    intro c a ha _ hi
    exact absurd ((val_lt_two_pow_iff a 0).mp ha i hi) (Nat.not_lt_zero _)
  | succ r ih =>
    intro c a ha hc hi
    by_cases har : a.val < 2 ^ r
    · exact ih har hc hi
    -- the largest variable of `S(a)` is `m = r`
    have hr : r < 4 := by
      by_contra h
      have h16 : (16 : ℕ) ≤ 2 ^ r :=
        calc (16 : ℕ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)
      exact har (lt_of_lt_of_le a.isLt h16)
    obtain ⟨m, hmr⟩ : ∃ m : Fin 4, m.val = r := ⟨⟨r, hr⟩, rfl⟩
    have hlt : ∀ j ∈ digitSet a, j.val < r + 1 := (val_lt_two_pow_iff a (r + 1)).mp ha
    have hma : m ∈ digitSet a := by
      obtain ⟨j, hj, hjr⟩ : ∃ j ∈ digitSet a, r ≤ j.val := by
        by_contra h
        push Not at h
        exact har ((val_lt_two_pow_iff a r).mpr h)
      have hjm : j = m := Fin.ext (by have := hlt j hj; omega)
      exact hjm ▸ hj
    -- `f = M c = x_m g + h` with `g = M d`, `d = ∂_m c`, and `h(y) = f(y \ m)`
    obtain ⟨f, hf_def⟩ : ∃ f, moebiusTransform c = f := ⟨_, rfl⟩
    obtain ⟨d, hd_def⟩ : ∃ d, derivative m c = d := ⟨_, rfl⟩
    obtain ⟨g, hg_def⟩ : ∃ g, moebiusTransform d = g := ⟨_, rfl⟩
    obtain ⟨h, hh_def⟩ : ∃ h : Fin 16 → ZMod 2, (fun y => f (digitErase y m)) = h := ⟨_, rfl⟩
    have hd : IsLeadingPosition d (digitErase a m) := by
      rw [← hd_def]
      exact isLeadingPosition_derivative hc hma
    have hdr : (digitErase a m).val < 2 ^ r := by
      rw [val_lt_two_pow_iff]
      intro j hj
      rw [digitSet_digitErase, Finset.mem_erase] at hj
      have h₁ := hlt j hj.2
      have h₂ : j.val ≠ m.val := fun h' => hj.1 (Fin.ext h')
      omega
    have hfgh : f = coordinateFunction m * g + h := by
      rw [← hg_def, ← hd_def, moebiusTransform_derivative, hf_def, ← hh_def]
      exact eq_coordinateFunction_mul_add f m
    -- `f` depends only on the first `r + 1` variables, `g` and `h` on the first `r`
    have hf : DependsOnFirstVariables (r + 1) f := by
      refine dependsOnFirstVariables_iff.mpr fun b hb => ?_
      rw [← hf_def, moebiusTransform_moebiusTransform]
      exact hc.apply_eq_zero_of_lt (Fin.lt_def.mpr (by omega))
    have hg : DependsOnFirstVariables m.val g := by
      refine dependsOnFirstVariables_iff.mpr fun b hb => ?_
      rw [← hg_def, moebiusTransform_moebiusTransform]
      exact hd.apply_eq_zero_of_lt (Fin.lt_def.mpr (by rw [hmr] at hb; omega))
    have hh : DependsOnFirstVariables m.val h := by
      rw [← hh_def]
      intro y y' hyy'
      refine hf _ _ fun j hj => ?_
      rw [coordinateFunction_digitErase, coordinateFunction_digitErase]
      split_ifs with hjm
      · rfl
      · exact hyy' j (by have h' : j.val ≠ m.val := fun h' => hjm (Fin.ext h'); omega)
    by_cases him : m = i
    · -- `σ` fixes `g` and `h` and adds `1` to `x_m`, so `f ∘ σ - f = g`
      subst him
      have hgσ := hflip.comp_eq hg
      have hhσ := hflip.comp_eq hh
      have hfσ : (fun y => f (σ y) - f y) = g := by
        funext y
        have hgy : g (σ y) = g y := congrFun hgσ y
        have hhy : h (σ y) = h y := congrFun hhσ y
        rw [congrFun hfgh (σ y), congrFun hfgh y]
        simp only [Pi.add_apply, Pi.mul_apply, hflip.coordinateFunction_apply_self, hgy, hhy]
        ring
      rw [pullbackDifference_apply, hf_def, hfσ, ← hg_def, moebiusTransform_moebiusTransform]
      exact hd
    · -- `f ∘ σ - f = x_m (g ∘ σ - g) + B` with `B` depending only on the first `r` variables
      have him' : i ∈ digitSet (digitErase a m) := by
        rw [digitSet_digitErase, Finset.mem_erase]
        exact ⟨Ne.symm him, hi⟩
      have hD := ih hdr hd him'
      have hB : DependsOnFirstVariables m.val fun y =>
          (coordinateFunction m (σ y) - coordinateFunction m y) * g (σ y) + (h (σ y) - h y) :=
        ((hσ m).mul (hσ.dependsOnFirstVariables_comp hg)).add
          ((hσ.dependsOnFirstVariables_comp hh).sub hh)
      have hsplit : pullbackDifference σ c =
          monomialMul (ofDigitSet {m}) (pullbackDifference σ d) + moebiusTransform fun y =>
            (coordinateFunction m (σ y) - coordinateFunction m y) * g (σ y) + (h (σ y) - h y) := by
        rw [pullbackDifference_apply, monomialMul_apply, moebiusTransform_pullbackDifference,
          hf_def, hg_def, digitSet_ofDigitSet, monomialFunction_singleton, ← map_add]
        refine congrArg moebiusTransform (funext fun y => ?_)
        rw [congrFun hfgh (σ y), congrFun hfgh y]
        simp only [Pi.add_apply, Pi.mul_apply]
        ring
      -- the first term has leading position `a \ i`, which contains `m`, and the second
      -- vanishes from `2 ^ m` on
      have hμ : IsLeadingPosition (monomialMul (ofDigitSet {m}) (pullbackDifference σ d))
          (digitErase a i) := by
        obtain ⟨hdisj, heq⟩ := digitUnion_digitErase_digitErase a m i hma him
        rw [← heq]
        exact isLeadingPosition_monomialMul hD hdisj
      have hai : 2 ^ m.val ≤ (digitErase a i).val := by
        by_contra h'
        have hm' := (val_lt_two_pow_iff _ m.val).mp (not_le.mp h') m (by
          rw [digitSet_digitErase, Finset.mem_erase]
          exact ⟨him, hma⟩)
        exact lt_irrefl _ hm'
      have hBz := dependsOnFirstVariables_iff.mp hB
      rw [hsplit]
      refine ⟨?_, fun b hb => ?_⟩
      · rw [Pi.add_apply, hBz _ hai, add_zero]
        exact hμ.apply_ne_zero
      · rw [Pi.add_apply, hμ.apply_eq_zero_of_lt hb, hBz b (hai.trans (Fin.lt_def.mp hb).le),
          add_zero]

/-- A triangular flip lowers the leading monomial: if `σ` is a triangular permutation of the
sixteen points and a lower-fixing flip of `i`, and `c` has leading position `a` with `i ∈ S(a)`,
then `D_σ c` has leading position `a \ i`. -/
theorem isLeadingPosition_pullbackDifference {σ : Perm (Fin 16)} {i : Fin 4}
    (hσ : IsTriangular σ) (hflip : IsLowerFixingFlip σ i) {c : Fin 16 → ZMod 2} {a : Fin 16}
    (hc : IsLeadingPosition c a) (hi : i ∈ digitSet a) :
    IsLeadingPosition (pullbackDifference σ c) (digitErase a i) :=
  isLeadingPosition_pullbackDifference_of_lt hσ hflip 4 a.isLt hc hi

end Lowering

section Shear

/-- The shear `θ` of the sixteen points: `θ(y) = y + e_0` if `3 ∈ S(y)` and `θ(y) = y`
otherwise, so it adds `x_3` to `x_0`. It is an involution. -/
def shear : Perm (Fin 16) :=
  Function.Involutive.toPerm (fun y => if 3 ∈ digitSet y then translate y 0 else y)
    (fun y => by revert y; decide +kernel)

/-- The value of the shear: `θ(y)` is `y + e_0` if `3 ∈ S(y)` and `y` otherwise. -/
theorem shear_apply (y : Fin 16) : shear y = if 3 ∈ digitSet y then translate y 0 else y :=
  rfl

/-- The shear is an involution: `θ(θ(y)) = y`. -/
@[simp]
theorem shear_shear (y : Fin 16) : shear (shear y) = y :=
  shear.left_inv y

/-- The shear is its own inverse. -/
@[simp]
theorem shear_symm : shear.symm = shear :=
  rfl

/-- The shear target `t(a)`: the index with digit set `(S(a) \ {0}) ∪ {3}`. It is used only for
`a` with `0 ∈ S(a)` and `3 ∉ S(a)`, where it is `a + 7`. -/
def shearTarget (a : Fin 16) : Fin 16 :=
  ofDigitSet ((digitSet a).erase 0 ∪ {3})

/-- The digit set of the shear target is `(S(a) \ {0}) ∪ {3}`. -/
@[simp]
theorem digitSet_shearTarget (a : Fin 16) : digitSet (shearTarget a) = (digitSet a).erase 0 ∪ {3} :=
  digitSet_ofDigitSet _

/-- The indices `a` with `0 ∈ S(a)` and `3 ∉ S(a)` are the odd `a < 8`. -/
theorem zero_mem_digitSet_and_three_notMem_digitSet_iff {a : Fin 16} :
    0 ∈ digitSet a ∧ 3 ∉ digitSet a ↔ a.val % 2 = 1 ∧ a.val < 8 := by
  revert a
  decide +kernel

/-- As an integer, the shear target is `t(a) = a + 7` when `0 ∈ S(a)` and `3 ∉ S(a)`. -/
theorem val_shearTarget {a : Fin 16} (h0 : 0 ∈ digitSet a) (h3 : 3 ∉ digitSet a) :
    (shearTarget a).val = a.val + 7 := by
  revert h0 h3
  revert a
  decide +kernel

/-- The shear multiplies the derivative in direction `0` by `x_3`:
`f(θ(y)) - f(y) = x_3(y) (f(y + e_0) - f(y))`. -/
theorem apply_shear_sub (f : Fin 16 → ZMod 2) (y : Fin 16) :
    f (shear y) - f y = coordinateFunction 3 y * (f (translate y 0) - f y) := by
  rw [shear_apply, coordinateFunction_apply]
  by_cases h : (3 : Fin 4) ∈ digitSet y
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, sub_self, zero_mul]

/-- The pullback difference of the shear is `D_θ = μ_{e_3} ∘ ∂_0`. -/
theorem pullbackDifference_shear :
    pullbackDifference shear = monomialMul (ofDigitSet {3}) ∘ₗ derivative 0 := by
  refine LinearMap.ext fun c => moebiusTransform_involutive.injective ?_
  rw [moebiusTransform_pullbackDifference, LinearMap.comp_apply, moebiusTransform_monomialMul,
    moebiusTransform_derivative, digitSet_ofDigitSet, monomialFunction_singleton]
  funext y
  rw [apply_shear_sub, Pi.mul_apply, Pi.sub_apply, translation_apply]

/-- The leading monomial after the shear, checked at every index: for `0 ∈ S(a)` and `3 ∉ S(a)`,
the index `(a \ 0) ∪ e_3` is the shear target, and `e_3` is disjoint from `a \ 0`. -/
private theorem digitUnion_digitErase_eq_shearTarget :
    ∀ a : Fin 16, 0 ∈ digitSet a → 3 ∉ digitSet a →
      Disjoint (digitSet (ofDigitSet {3})) (digitSet (digitErase a 0)) ∧
        digitUnion (digitErase a 0) (ofDigitSet {3}) = shearTarget a := by
  decide +kernel

/-- The shear moves the leading monomial to the shear target: if `c` has leading position `a`
with `0 ∈ S(a)` and `3 ∉ S(a)`, then `D_θ c` has leading position `t(a)`. -/
theorem isLeadingPosition_pullbackDifference_shear {c : Fin 16 → ZMod 2} {a : Fin 16}
    (hc : IsLeadingPosition c a) (h0 : 0 ∈ digitSet a) (h3 : 3 ∉ digitSet a) :
    IsLeadingPosition (pullbackDifference shear c) (shearTarget a) := by
  obtain ⟨hdisj, heq⟩ := digitUnion_digitErase_eq_shearTarget a h0 h3
  rw [pullbackDifference_shear, LinearMap.comp_apply, ← heq]
  exact isLeadingPosition_monomialMul (isLeadingPosition_derivative hc h0) hdisj

end Shear

end Erdos1162.AlgebraicNormalForm
