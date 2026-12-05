module

public import Erdos1162.QuadraticRelationSurjections
public import Erdos1162.QuadraticRelationIncidence
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Counting mixed square relation maps

Defines `MixedSquareRelationMaps L q`, the linear maps `E → (W × A) × ∏ V i` over `ZMod 2`,
`A = (ZMod 2)^a`, with surjective quadratic blocks satisfying the square relations of `L`. Splitting
such a map into its free part and its quadratic blocks, `natCard_mixedSquareRelationMaps_le` bounds
their number, when every `V i` has dimension at least two, by `M^j·2^{dim E·(d - 2j)}`, where
`d = dim W + a + Σ dim V i`, `j` is the rank of the projected quadratic relations and `M` bounds the
pullback multiplicities.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

section MixedRelations

variable {a : ℕ} {E W ι : Type} [Fintype ι]
variable [AddCommGroup E] [Module (ZMod 2) E]
variable [FiniteDimensional (ZMod 2) E] [Finite E]
variable [AddCommGroup W] [Module (ZMod 2) W]
variable [FiniteDimensional (ZMod 2) W] [Finite W]
variable {V : ι → Type} [∀ i, AddCommGroup (V i)]
variable [∀ i, Module (ZMod 2) (V i)]
variable [∀ i, FiniteDimensional (ZMod 2) (V i)]
variable [∀ i, Finite (V i)]

/-- The field with two elements. -/
local notation "K" => ZMod 2
/-- The linear coordinates of a mixed relation. -/
local notation "A" => (Fin a → K)

/-- Linear maps into `(W × A) × ∏ i, V i` with surjective quadratic blocks, such that
every relation `r ∈ L` holds at every point: the linear coordinates of `r` read off
the `A`-part, and its quadratic coordinates combine the forms `q i` on the blocks. -/
abbrev MixedSquareRelationMaps
    (L : Submodule K (A × (ι → K))) (q : ∀ i, QuadraticForm K (V i)) :=
  {φ : E →ₗ[K] (W × A) × ((i : ι) → V i) //
    (∀ i, Function.Surjective fun y => (φ y).2 i) ∧
      ∀ (r : L) (y : E),
        (∑ i, r.1.1 i * (φ y).1.2 i) + (∑ i, r.1.2 i * q i ((φ y).2 i)) = 0}

/-- A relation of `L` lying over a given projected quadratic relation. -/
private noncomputable def liftRelation (L : Submodule K (A × (ι → K)))
    (c : L.map (LinearMap.snd K A (ι → K))) : L :=
  ⟨(Submodule.mem_map.mp c.2).choose, (Submodule.mem_map.mp c.2).choose_spec.1⟩

omit [Fintype ι] in
private theorem liftRelation_snd (L : Submodule K (A × (ι → K)))
    (c : L.map (LinearMap.snd K A (ι → K))) : (liftRelation L c).1.2 = c.1 :=
  (Submodule.mem_map.mp c.2).choose_spec.2

/-- The linear coordinates of `r`, evaluated on the free part `g`. -/
private noncomputable def linearCoordinates (g : E →ₗ[K] W × A) (r : A × (ι → K)) :
    E →ₗ[K] K :=
  ∑ i, r.1 i • (LinearMap.proj i ∘ₗ LinearMap.snd K W A ∘ₗ g)

omit [Fintype ι] [FiniteDimensional K E] [Finite E] [FiniteDimensional K W] [Finite W] in
private theorem linearCoordinates_apply (g : E →ₗ[K] W × A) (r : A × (ι → K)) (y : E) :
    linearCoordinates g r y = ∑ i, r.1 i * (g y).2 i := by
  simp [linearCoordinates]

/-- Given the free part `g`, the quadratic relations of the projection of `L` must take
these values: the square of the linear coordinates, which over `ZMod 2` is the linear
form itself. -/
private noncomputable def forcedForms (L : Submodule K (A × (ι → K))) (g : E →ₗ[K] W × A)
    (c : L.map (LinearMap.snd K A (ι → K))) : QuadraticForm K E :=
  QuadraticMap.linMulLin (linearCoordinates g (liftRelation L c).1)
    (linearCoordinates g (liftRelation L c).1)

/-- Split a mixed map into its free part and its tuple of quadratic blocks. -/
private noncomputable def splitMixedMap (L : Submodule K (A × (ι → K)))
    (q : ∀ i, QuadraticForm K (V i)) (φ : MixedSquareRelationMaps (E := E) (W := W) L q) :
    Σ g : E →ₗ[K] W × A,
      ↥(surjectionTuples E (L.map (LinearMap.snd K A (ι → K))) q (forcedForms L g)) :=
  ⟨LinearMap.fst K (W × A) ((i : ι) → V i) ∘ₗ φ.1,
    ⟨fun i => factorComponent φ.1 i, fun i => φ.2.1 i, fun c => by
      have hsquare : ∀ t : K, t * t = t := by decide
      have hchar : ∀ s t : K, s + t = 0 → t = s := by decide
      have hrel := φ.2.2 (liftRelation L c)
      ext y
      have hy := hrel y
      rw [liftRelation_snd] at hy
      have hlhs : (∑ i, c.1 i • (q i).comp (factorComponent φ.1 i)) y =
          ∑ i, c.1 i * q i ((φ.1 y).2 i) := by
        simp [factorComponent]
      rw [hlhs, forcedForms, QuadraticMap.linMulLin_apply, hsquare, linearCoordinates_apply]
      exact hchar _ _ hy⟩⟩

omit [FiniteDimensional K E] [Finite E] [FiniteDimensional K W] [Finite W]
  [∀ i, FiniteDimensional K (V i)] [∀ i, Finite (V i)] in
private theorem splitMixedMap_injective (L : Submodule K (A × (ι → K)))
    (q : ∀ i, QuadraticForm K (V i)) :
    Function.Injective (splitMixedMap (E := E) (W := W) L q) := by
  let assemble : (Σ g : E →ₗ[K] W × A,
      ↥(surjectionTuples E (L.map (LinearMap.snd K A (ι → K))) q (forcedForms L g))) →
      E →ₗ[K] (W × A) × ((i : ι) → V i) :=
    fun s => s.1.prod (LinearMap.pi s.2.1)
  have hassemble (φ : MixedSquareRelationMaps (E := E) (W := W) L q) :
      assemble (splitMixedMap L q φ) = φ.1 :=
    LinearMap.ext fun _ => rfl
  intro φ ψ h
  apply Subtype.ext
  calc
    φ.1 = assemble (splitMixedMap L q φ) := (hassemble φ).symm
    _ = assemble (splitMixedMap L q ψ) := congrArg assemble h
    _ = ψ.1 := hassemble ψ

/-- Mixed relation maps are counted by their free part and the affine count of the
quadratic blocks. Each projected quadratic relation saves two dimensions. -/
theorem natCard_mixedSquareRelationMaps_le
    (L : Submodule K (A × (ι → K))) (q : ∀ i, QuadraticForm K (V i))
    (M : ℕ) (hpull : PullbackMultiplicityAtMost q M E)
    (hdim : ∀ i, 2 ≤ Module.finrank K (V i)) :
    let B := L.map (LinearMap.snd K A (ι → K))
    let j := Module.finrank K B
    let d := Module.finrank K W + a + ∑ i, Module.finrank K (V i)
    Nat.card (MixedSquareRelationMaps (E := E) (W := W) L q) ≤
      M ^ j * 2 ^ (Module.finrank K E * (d - 2 * j)) := by
  intro B j d
  have hfree : Finite (E →ₗ[K] W × A) :=
    .of_injective (fun g => (g : E → W × A)) DFunLike.coe_injective
  have hblocks : ∀ i, Finite (E →ₗ[K] V i) :=
    fun i => .of_injective (fun g => (g : E → V i)) DFunLike.coe_injective
  let := Fintype.ofFinite (E →ₗ[K] W × A)
  let := fun g : E →ₗ[K] W × A => Fintype.ofFinite (surjectionTuples E B q (forcedForms L g))
  have hrel : 2 * j ≤ ∑ i, Module.finrank K (V i) := two_mul_finrank_relation_le_sum_finrank B hdim
  refine (Nat.card_le_card_of_injective _ (splitMixedMap_injective L q)).trans ?_
  rw [Nat.card_sigma]
  calc ∑ g : E →ₗ[K] W × A, Nat.card (surjectionTuples E B q (forcedForms L g))
      ≤ ∑ _g : E →ₗ[K] W × A, M ^ j *
          2 ^ (Module.finrank K E * (∑ i, Module.finrank K (V i) - 2 * j)) :=
        Finset.sum_le_sum fun g _ => natCard_surjectionTuples_le hdim B q _ (M := M) hpull
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
          natCard_linearMap, Module.finrank_prod, Module.finrank_fin_fun]
        change _ = M ^ j * 2 ^ (Module.finrank K E *
          (Module.finrank K W + a + ∑ i, Module.finrank K (V i) - 2 * j))
        rw [Nat.add_sub_assoc hrel, Nat.mul_add, pow_add]
        ring

end MixedRelations

end Erdos1162
