module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! Subspaces stable under a family of diagonal sign operators.

A family of functions `χ λ : T → 𝔽₃`, for `λ` in a finite set `Λ`, gives for each `t ∈ T` the
diagonal sign operator `D_t` on `𝔽₃^Λ`, `(D_t v)_λ = χ_λ(t) v_λ`. When every value is `±1`,
each `D_t` is an involution and `2` is invertible in `𝔽₃`, so a subspace stable under `D_t`
contains the parts `(v ± D_t v) / 2` of its vectors on the coordinates where `χ_λ(t)` is `1`
or `-1`. Splitting by finitely many points of `T` that separate the distinct functions `χ_λ`
shows that a stable subspace contains the part of each of its vectors on each class of
coordinates with equal functions. So a stable subspace is determined by its restrictions to
the classes, which bounds the number of stable subspaces by a product over the classes. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

variable {Λ T : Type*} (χ : Λ → T → ZMod 3)

/-- The diagonal sign operator `D_t` on `𝔽₃^Λ`, `(D_t v)_λ = χ_λ(t) v_λ`. -/
def signOperator (t : T) : Module.End (ZMod 3) (Λ → ZMod 3) where
  toFun v l := χ l t * v l
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The value formula of the sign operator: `(D_t v)_λ = χ_λ(t) v_λ`. -/
@[simp]
theorem signOperator_apply (t : T) (v : Λ → ZMod 3) (l : Λ) :
    signOperator χ t v l = χ l t * v l :=
  rfl

/-- The set `𝒮(χ)` of subspaces `K ≤ 𝔽₃^Λ` with `D_t K ⊆ K` for every `t ∈ T`. -/
def signStableSubspaces : Set (Submodule (ZMod 3) (Λ → ZMod 3)) :=
  {K | ∀ t, ∀ v ∈ K, signOperator χ t v ∈ K}

/-- A subspace `K` lies in `𝒮(χ)` exactly when `D_t v ∈ K` for every `t ∈ T` and `v ∈ K`. -/
theorem mem_signStableSubspaces {K : Submodule (ZMod 3) (Λ → ZMod 3)} :
    K ∈ signStableSubspaces χ ↔ ∀ t, ∀ v ∈ K, signOperator χ t v ∈ K :=
  Iff.rfl

/-- For finite `Λ` the set `𝒮(χ)` of stable subspaces is finite. -/
theorem signStableSubspaces_finite [Finite Λ] : (signStableSubspaces χ).Finite :=
  have : Finite (Submodule (ZMod 3) (Λ → ZMod 3)) :=
    Finite.of_injective (fun K => (K : Set (Λ → ZMod 3))) SetLike.coe_injective
  Set.toFinite _

/-- For finite `Λ` the stable subspaces form a finite type. -/
instance finite_signStableSubspaces [Finite Λ] : Finite (signStableSubspaces χ) :=
  (signStableSubspaces_finite χ).to_subtype

variable {χ}

/-- Splitting by one sign operator: when every value of `χ` is `±1`, a stable subspace that
contains `v` contains the part of `v` on the coordinates `λ` with `χ_λ(t) = c`, for `c = ±1`. -/
theorem indicator_sign_mem_of_mem_signStableSubspaces (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1)
    {K : Submodule (ZMod 3) (Λ → ZMod 3)} (hK : K ∈ signStableSubspaces χ)
    {v : Λ → ZMod 3} (hv : v ∈ K) (t : T) {c : ZMod 3} (hc : c = 1 ∨ c = -1) :
    {l | χ l t = c}.indicator v ∈ K := by
  classical
  -- the part is `(v + c D_t v) / 2`, and `1 / 2 = 2` in `𝔽₃`
  have hsign : ∀ x y : ZMod 3, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
      (if y = x then 1 else 0) = 2 * (1 + x * y) := by
    decide +kernel
  have hpart : {l | χ l t = c}.indicator v = (2 : ZMod 3) • (v + c • signOperator χ t v) := by
    funext l
    have h := hsign c (χ l t) hc (hχ l t)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply,
      signOperator_apply, smul_eq_mul]
    split_ifs at h ⊢ <;> linear_combination v l * h
  rw [hpart]
  exact K.smul_mem _ (K.add_mem hv (K.smul_mem _ (hK t v hv)))

/-- A stable subspace that contains `v` contains the part of `v` on the coordinates `λ` whose
function `χ_λ` equals `χ_{λ₀}`, when every value of `χ` is `±1`. -/
theorem indicator_class_mem_of_mem_signStableSubspaces [Finite Λ]
    (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1) {K : Submodule (ZMod 3) (Λ → ZMod 3)}
    (hK : K ∈ signStableSubspaces χ) {v : Λ → ZMod 3} (hv : v ∈ K) (l₀ : Λ) :
    {l | χ l = χ l₀}.indicator v ∈ K := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ
  -- split off the coordinates of a finite set of other classes, one at a time
  have key : ∀ s : Finset Λ, ∃ w ∈ K, (∀ l, χ l = χ l₀ → w l = v l) ∧
      ∀ l ∈ s, χ l ≠ χ l₀ → w l = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, fun _ _ => rfl, by simp⟩
    | insert l' s _ ih =>
      obtain ⟨w, hw, hwv, hw0⟩ := ih
      by_cases hl' : χ l' = χ l₀
      · refine ⟨w, hw, hwv, fun l hl hne => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact absurd hl' hne
        · exact hw0 l hl hne
      · -- a point `t` where `χ_{l'}` and `χ_{λ₀}` differ separates the class of `l'`
        obtain ⟨t, ht⟩ := Function.ne_iff.mp hl'
        refine ⟨_, indicator_sign_mem_of_mem_signStableSubspaces hχ hK hw t (hχ l₀ t),
          fun l hl => ?_, fun l hl hne => ?_⟩
        · simp [hl, hwv l hl]
        · rcases Finset.mem_insert.mp hl with rfl | hl
          · simp [ht]
          · simp [Set.indicator_apply, hw0 l hl hne]
  obtain ⟨w, hw, hwv, hw0⟩ := key Finset.univ
  convert hw using 1
  funext l
  by_cases h : χ l = χ l₀
  · rw [Set.indicator_of_mem (show l ∈ {l | χ l = χ l₀} from h), hwv l h]
  · rw [Set.indicator_of_notMem (show l ∉ {l | χ l = χ l₀} from h),
      hw0 l (Finset.mem_univ l) h]

/-- Stable subspaces split along sign classes: let every value of `χ` be `±1` and let
`r : Λ → α` label the classes, `r λ = r λ'` exactly when `χ_λ = χ_{λ'}`. Then a stable subspace
that contains `v` contains, for each label `a`, the vector that agrees with `v` on
`Λ_a = r⁻¹(a)` and vanishes elsewhere. -/
theorem indicator_label_mem_of_mem_signStableSubspaces {α : Type*} [Finite Λ]
    (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1) (r : Λ → α) (hr : ∀ l l', r l = r l' ↔ χ l = χ l')
    {K : Submodule (ZMod 3) (Λ → ZMod 3)} (hK : K ∈ signStableSubspaces χ)
    {v : Λ → ZMod 3} (hv : v ∈ K) (a : α) :
    {l | r l = a}.indicator v ∈ K := by
  by_cases ha : ∃ l₀, r l₀ = a
  · obtain ⟨l₀, rfl⟩ := ha
    simpa only [hr] using indicator_class_mem_of_mem_signStableSubspaces hχ hK hv l₀
  · rw [show {l | r l = a}.indicator v = 0 from funext fun l =>
      Set.indicator_of_notMem (show l ∉ {l | r l = a} from fun hl => ha ⟨l, hl⟩) v]
    exact K.zero_mem

/-- A stable subspace is determined by its restrictions `π_a(K)` to the label classes
`Λ_a = r⁻¹(a)`, where `π_a : 𝔽₃^Λ → 𝔽₃^{Λ_a}` restricts a vector to the coordinates in
`Λ_a`, when every value of `χ` is `±1` and `r λ = r λ'` exactly when `χ_λ = χ_{λ'}`. -/
theorem injective_map_restrict_signStableSubspaces {α : Type*} [Fintype α] [Finite Λ]
    (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1) (r : Λ → α) (hr : ∀ l l', r l = r l' ↔ χ l = χ l') :
    Function.Injective fun K : signStableSubspaces χ => fun a =>
      (K : Submodule (ZMod 3) (Λ → ZMod 3)).map
        (LinearMap.funLeft (ZMod 3) (ZMod 3) (Subtype.val : {l // r l = a} → Λ)) := by
  classical
  -- `K ≤ K'` when the restrictions of `K` lie in those of `K'`
  have hle : ∀ K K' : signStableSubspaces χ,
      (∀ a, (K : Submodule (ZMod 3) (Λ → ZMod 3)).map
          (LinearMap.funLeft (ZMod 3) (ZMod 3) (Subtype.val : {l // r l = a} → Λ)) ≤
        (K' : Submodule (ZMod 3) (Λ → ZMod 3)).map
          (LinearMap.funLeft (ZMod 3) (ZMod 3) (Subtype.val : {l // r l = a} → Λ))) →
      (K : Submodule (ZMod 3) (Λ → ZMod 3)) ≤ K' := by
    intro K K' h v hv
    -- `v` is the sum of its parts on the label classes
    have hsum : v = ∑ a, {l | r l = a}.indicator v := by
      funext l
      simp [Finset.sum_apply, Set.indicator_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun a _ => ?_
    obtain ⟨v', hv', hv'v⟩ := h a ⟨v, hv, rfl⟩
    have hpart : {l | r l = a}.indicator v' = {l | r l = a}.indicator v :=
      Set.indicator_congr fun l hl => congrFun hv'v ⟨l, hl⟩
    rw [← hpart]
    exact indicator_label_mem_of_mem_signStableSubspaces hχ r hr K'.2 hv' a
  intro K K' h
  exact Subtype.ext (le_antisymm (hle K K' fun a => (congrFun h a).le)
    (hle K' K fun a => (congrFun h a).ge))

/-- The number of stable subspaces is at most the product over the label classes `Λ_a` of the
number of subspaces of `𝔽₃^{Λ_a}`, when every value of `χ` is `±1` and `r λ = r λ'` exactly
when `χ_λ = χ_{λ'}`. -/
theorem natCard_signStableSubspaces_le {α : Type*} [Fintype α] [Finite Λ]
    (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1) (r : Λ → α) (hr : ∀ l l', r l = r l' ↔ χ l = χ l') :
    Nat.card (signStableSubspaces χ) ≤
      ∏ a, Nat.card (Submodule (ZMod 3) ({l // r l = a} → ZMod 3)) := by
  have : ∀ a, Finite (Submodule (ZMod 3) ({l // r l = a} → ZMod 3)) := fun a =>
    Finite.of_injective (fun K => (K : Set ({l // r l = a} → ZMod 3))) SetLike.coe_injective
  rw [← Nat.card_pi]
  exact Nat.card_le_card_of_injective _ (injective_map_restrict_signStableSubspaces hχ r hr)

end Erdos1162
