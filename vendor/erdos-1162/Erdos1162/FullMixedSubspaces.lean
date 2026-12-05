module

public import Erdos1162.BinaryProductRelationFibre
import Erdos1162.MixedCyclicFourSquareMaps
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full mixed subspaces

Mixed data are a linear isomorphism `e : 𝔽₂^d → (W × 𝔽₂^a) × ∏_i V_i`, the mixed coordinate
isomorphism, and quadratic forms `q_i` on the heavy factors `V_i`. For a mixed relation space
`L ≤ 𝔽₂^a × 𝔽₂^ι`, a subspace `U ≤ 𝔽₂^d` is full when every light coordinate and every heavy
coordinate maps `U` onto its target and `L` vanishes on `U`.

The weighted count: with `a ≥ 1`, every `dim V_i ≥ 2`, `j = dim L_h` and pullback multiplicity at
most `M` on `𝔽₂^k`, the number `N` of `k`-dimensional full subspaces satisfies
`N · 2^(k dim L) ≤ 4 [d k]₂ M^j 2^(k (a - 1)) / 2^(k j)`. Composing with `e` turns the injective
linear maps with full image into mixed relation maps (`Erdos1162.MixedSquareRelationMaps`), which
bounds `N` by `4 [d k]₂ M^j / 2^(2 k j)`; and a full subspace keeps the first unit vector out of
the pure light part `L₀` (`Erdos1162.binaryProductPureLeft`), so `dim L ≤ (a - 1) + j` with
`L_h = Erdos1162.binaryProductProjectRight L`.
-/

@[expose] public section

namespace Erdos1162

open Module

section Fullness

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod 2) (V i)] {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {a d : ℕ}

/-- For mixed data `e : 𝔽₂^d → (W × 𝔽₂^a) × ∏_i V_i` and forms `q_i` on `V_i`, a subspace
`U ≤ 𝔽₂^d` is full for the mixed relation space `L ≤ 𝔽₂^a × 𝔽₂^ι` if every light coordinate and
every heavy coordinate maps `U` onto its target and `L` vanishes on `U`. -/
structure IsFullMixedSubspace
    (e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2)))
    (U : Submodule (ZMod 2) (Fin d → ZMod 2)) : Prop where
  /-- Fullness from the surjectivity of the light and heavy coordinates on `U` and the vanishing
  of `L` on `U`. -/
  mk ::
  /-- Every light coordinate is onto on `U`: the map `U → 𝔽₂`, `u ↦ e(u)_{Λ,l}`, is
  surjective. -/
  light_surjective : ∀ l : Fin a, Function.Surjective fun u : U => (e u).1.2 l
  /-- Every heavy coordinate is onto on `U`: the map `U → V_i`, `u ↦ e(u)_i`, is surjective. -/
  heavy_surjective : ∀ i, Function.Surjective fun u : U => (e u).2 i
  /-- `L` vanishes on `U`: `∑_l λ_l e(u)_{Λ,l} + ∑_i μ_i q_i(e(u)_i) = 0` for every `(λ, μ) ∈ L`
  and every `u ∈ U`. -/
  vanishes : ∀ r ∈ L, ∀ u ∈ U, ∑ l, r.1 l * (e u).1.2 l + ∑ i, r.2 i * q i ((e u).2 i) = 0

/-- A subspace is full exactly when every light coordinate is onto on it, every heavy coordinate
is onto on it, and `L` vanishes on it. -/
theorem isFullMixedSubspace_iff
    {e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i)}
    {q : ∀ i, QuadraticForm (ZMod 2) (V i)}
    {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2))}
    {U : Submodule (ZMod 2) (Fin d → ZMod 2)} :
    IsFullMixedSubspace e q L U ↔
      (∀ l : Fin a, Function.Surjective fun u : U => (e u).1.2 l) ∧
        (∀ i, Function.Surjective fun u : U => (e u).2 i) ∧
          ∀ r ∈ L, ∀ u ∈ U, ∑ l, r.1 l * (e u).1.2 l + ∑ i, r.2 i * q i ((e u).2 i) = 0 :=
  ⟨fun h => ⟨h.light_surjective, h.heavy_surjective, h.vanishes⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- If some subspace is full for `L` and `a ≥ 1`, then `dim L ≤ (a - 1) + dim L_h`: the first
unit vector of `𝔽₂^a` lies outside the pure light part `L₀`, since the first light coordinate
takes the value `1` on the subspace. -/
private theorem finrank_le_of_isFullMixedSubspace
    {e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i)}
    {q : ∀ i, QuadraticForm (ZMod 2) (V i)}
    {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2))}
    {U : Submodule (ZMod 2) (Fin d → ZMod 2)} (hU : IsFullMixedSubspace e q L U) (ha : 1 ≤ a) :
    finrank (ZMod 2) L ≤ a - 1 + finrank (ZMod 2) (binaryProductProjectRight L) := by
  have hlight : finrank (ZMod 2) (binaryProductPureLeft L) < a := by
    have h := Submodule.finrank_lt (K := ZMod 2) (s := binaryProductPureLeft L) fun htop => by
      -- the first unit vector would give a relation that fails on `U`
      have h0 : (Pi.single ⟨0, ha⟩ 1 : Fin a → ZMod 2) ∈ binaryProductPureLeft L :=
        htop ▸ Submodule.mem_top
      obtain ⟨⟨u, hu⟩, hu1⟩ := hU.light_surjective ⟨0, ha⟩ 1
      have hu1 : (e u).1.2 ⟨0, ha⟩ = 1 := hu1
      have hvan := hU.vanishes (Pi.single ⟨0, ha⟩ 1, 0) h0 u hu
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Pi.zero_apply, Finset.sum_const_zero, add_zero] at hvan
      rw [hvan] at hu1
      exact absurd hu1 (by decide)
    rwa [finrank_fin_fun] at h
  have := finrank_binaryProductRelation_eq L
  omega

end Fullness

variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod 2) (V i)] {W : Type} [AddCommGroup W] [Module (ZMod 2) W] {a d : ℕ}

/-- The weighted count of full mixed subspaces: let `a ≥ 1`, let every `V_i` have dimension at
least two, let `k ≤ d`, and let `q` have pullback multiplicity at most `M` on `𝔽₂^k`. Then the
number `N` of `k`-dimensional subspaces of `𝔽₂^d` that are full for `L` satisfies
`N · 2^(k dim L) ≤ 4 [d k]₂ M^j 2^(k (a - 1)) / 2^(k j)`, where `j = dim L_h`. -/
theorem natCard_isFullMixedSubspace_mul_le [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)]
    (e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i))
    (ha : 1 ≤ a) (L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2))) {k M : ℕ}
    (hk : k ≤ d) (hM : PullbackMultiplicityAtMost q M (Fin k → ZMod 2)) :
    (Nat.card {U : Submodule (ZMod 2) (Fin d → ZMod 2) //
        finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L U} : ℝ) *
        2 ^ (k * finrank (ZMod 2) L) ≤
      4 * binaryRankCount d k * (M : ℝ) ^ finrank (ZMod 2) (binaryProductProjectRight L) *
        2 ^ (k * (a - 1)) / 2 ^ (k * finrank (ZMod 2) (binaryProductProjectRight L)) := by
  set j := finrank (ZMod 2) (binaryProductProjectRight L)
  have hd : finrank (ZMod 2) W + a + ∑ i, finrank (ZMod 2) (V i) = d := by
    have h := e.finrank_eq
    rw [finrank_fin_fun, Module.finrank_prod, Module.finrank_prod, finrank_fin_fun,
      Module.finrank_pi_fintype] at h
    exact h.symm
  obtain ⟨m, hm⟩ : ∃ m, d = 2 * j + m := by
    have := two_mul_finrank_relation_le_sum_finrank (binaryProductProjectRight L) hV
    exact ⟨d - 2 * j, by omega⟩
  -- the injective linear maps with full image, composed with `e`, are mixed relation maps
  have hX : (Nat.card {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
      Function.Injective φ ∧ IsFullMixedSubspace e q L (LinearMap.range φ)} : ℝ) ≤
        (M : ℝ) ^ j * 2 ^ (k * m) := by
    let encode (φ : {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
        Function.Injective φ ∧ IsFullMixedSubspace e q L (LinearMap.range φ)}) :
        MixedSquareRelationMaps (E := Fin k → ZMod 2) (W := W) L q :=
      ⟨e.toLinearMap.comp φ.1, fun i y => by
          obtain ⟨⟨u, hu⟩, hu'⟩ := φ.2.2.heavy_surjective i y
          obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu
          exact ⟨x, hu'⟩,
        fun r x => φ.2.2.vanishes r.1 r.2 (φ.1 x) (LinearMap.mem_range_self φ.1 x)⟩
    have hencode : Function.Injective encode := by
      intro φ ψ h
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply e.injective
      exact LinearMap.congr_fun (congrArg Subtype.val h) x
    have : Finite ((Fin k → ZMod 2) →ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i)) :=
      Module.finite_of_finite (ZMod 2)
    have : Finite W := Module.finite_of_finite (ZMod 2)
    have (i : ι) : Finite (V i) := Module.finite_of_finite (ZMod 2)
    have hcard := natCard_mixedSquareRelationMaps_le (E := Fin k → ZMod 2) (W := W) L q M hM hV
    change Nat.card _ ≤ M ^ j * 2 ^ (finrank (ZMod 2) (Fin k → ZMod 2) *
      (finrank (ZMod 2) W + a + ∑ i, finrank (ZMod 2) (V i) - 2 * j)) at hcard
    rw [finrank_fin_fun, hd, show d - 2 * j = m by omega] at hcard
    exact_mod_cast (Nat.card_le_card_of_injective encode hencode).trans hcard
  have hY := natCard_finrank_le_of_natCard_injective_le hk (IsFullMixedSubspace e q L) _ hX
  by_cases hN : Nat.card {U : Submodule (ZMod 2) (Fin d → ZMod 2) //
      finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L U} = 0
  · rw [hN, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨⟨U, -, hU⟩⟩ := (Nat.card_ne_zero.mp hN).1
  have hL := finrank_le_of_isFullMixedSubspace hU ha
  have hpow : (2 : ℝ) ^ (d * k) = 2 ^ (k * m) * 2 ^ (k * j) * 2 ^ (k * j) := by
    rw [← pow_add, ← pow_add, hm]
    ring_nf
  calc
    _ ≤ (Nat.card {U : Submodule (ZMod 2) (Fin d → ZMod 2) //
          finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L U} : ℝ) *
          (2 ^ (k * (a - 1)) * 2 ^ (k * j)) := by
      rw [← pow_add, ← mul_add]
      gcongr
      norm_num
    _ ≤ 4 * binaryRankCount d k * ((M : ℝ) ^ j * 2 ^ (k * m)) / 2 ^ (d * k) *
          (2 ^ (k * (a - 1)) * 2 ^ (k * j)) :=
      mul_le_mul_of_nonneg_right hY (by positivity)
    _ = _ := by
      rw [hpow]
      field_simp

end Erdos1162
