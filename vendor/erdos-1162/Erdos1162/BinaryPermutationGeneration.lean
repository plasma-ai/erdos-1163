module

public import Erdos1162.NilpotentOperatorGeneration
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Stable binary function modules and their generation

Defines the pullback action of a group on binary functions (`shift`), invariance of a subspace under
this action (`Stable`), and generation by the translates of a specified number of vectors
(`Generated`). For a subspace stable under the whole group, the generator bound is monotone in the
number of seeds (`Generated.mono`), and a bound for a subgroup also holds for the whole group
(`Generated.of_subgroup`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.BinaryPermutationGeneration

/-- A group element acts on functions by pullback along its inverse. -/
def shift {G I : Type*} [Group G] [MulAction G I] (g : G) :
    Module.End (ZMod 2) (I → ZMod 2) where
  toFun v i := v (g⁻¹ • i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem shift_apply {G I : Type*} [Group G] [MulAction G I]
    (g : G) (v : I → ZMod 2) (i : I) : shift g v i = v (g⁻¹ • i) := rfl

/-- The function submodule is preserved by all the original permutations. -/
def Stable (G : Type*) {I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) : Prop :=
  ∀ (g : G) (v) (_ : v ∈ M), shift g v ∈ M

/-- The spans of the original group translates of `n` seeds fill `M`. -/
def Generated (G : Type*) {I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (n : ℕ) : Prop :=
  ∃ a : Fin n → M,
    Submodule.span (ZMod 2) (Set.range fun gi : G × Fin n => shift gi.1 (a gi.2).val) = M

theorem Generated.mono {G I : Type*} [Group G] [MulAction G I]
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable G M)
    {n m : ℕ} (hnm : n ≤ m) (h : Generated G M n) : Generated G M m := by
  obtain ⟨a,ha⟩ := h
  let b (i : Fin m) : M := if hi : i.val < n then a ⟨i.val,hi⟩ else 0
  refine ⟨b, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨⟨g,i⟩,rfl⟩
    exact hM g _ (b i).property
  · apply ha.ge.trans
    apply Submodule.span_mono
    rintro _ ⟨⟨g,i⟩,rfl⟩
    refine ⟨(g,i.castLE hnm),?_⟩
    simp [b,i.isLt]

theorem Generated.of_subgroup {G I : Type*} [Group G] [MulAction G I]
    (K : Subgroup G) {M : Submodule (ZMod 2) (I → ZMod 2)} {n : ℕ}
    (hM : Stable G M) (h : Generated K M n) : Generated G M n := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨⟨g,i⟩,rfl⟩
    exact hM g _ (a i).property
  · apply ha.ge.trans
    apply Submodule.span_mono
    rintro _ ⟨⟨g,i⟩,rfl⟩
    exact ⟨(g.val,i),rfl⟩

end Erdos1162.BinaryPermutationGeneration
