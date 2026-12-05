module

public import Erdos1162.NormalGenerationNumber
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Rank
import Erdos1162.DegreeEightOrdinaryRank

/-! The excess of a group at a degree.

The excess of a group `G` at degree `n` is `i` when the largest normal generation number of a
normal subgroup of `G` is `n / 4 + i`, compared as real numbers. At most one `i` qualifies.

Under excess one, if every normal subgroup of a finite nilpotent group `G` needing more than
`n / 4` normal generators is `G` itself, then every quotient of `G` with a normal subgroup
needing more than `n / 4` normal generators has the rank of `G`. -/

@[expose] public section

namespace Erdos1162

open Subgroup

/-- The excess of `G` at degree `n` is `i`: some normal subgroup `V` of `G` has
`d_G(V) = n / 4 + i`, and every normal subgroup `V` has `d_G(V) ≤ n / 4 + i`, as real
numbers. -/
def HasExcess (G : Type*) [Group G] (n i : ℕ) : Prop :=
  (∃ V : Subgroup G, V.Normal ∧ (normalGenerationNumber V : ℝ) = n / 4 + i) ∧
    ∀ V : Subgroup G, V.Normal → (normalGenerationNumber V : ℝ) ≤ n / 4 + i

/-- For given `G` and `n`, at most one excess qualifies. -/
theorem HasExcess.unique {G : Type*} [Group G] {n i j : ℕ} (hi : HasExcess G n i)
    (hj : HasExcess G n j) : i = j := by
  obtain ⟨⟨V, hV, hVi⟩, hi⟩ := hi
  obtain ⟨⟨W, hW, hWj⟩, hj⟩ := hj
  have h₁ := hj V hV
  have h₂ := hi W hW
  rw [hVi] at h₁
  rw [hWj] at h₂
  exact_mod_cast le_antisymm (le_of_add_le_add_left h₁) (le_of_add_le_add_left h₂)

/-- Let `f : G → Q` be a surjective homomorphism of finite groups with `G` nilpotent, and let
the excess of `G` at degree `n` be one, with every normal subgroup `U` of `G` such that
`d_G(U) > n / 4` equal to `G`. If some normal subgroup `W` of `Q` has `d_Q(W) > n / 4`, then
`rk(Q) = rk(G)`. -/
theorem rank_eq_of_hasExcess_one {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]
    [Group.IsNilpotent G] (f : G →* Q) (hf : Function.Surjective f) {n : ℕ}
    (hG : HasExcess G n 1)
    (hU : ∀ U : Subgroup G, U.Normal → (n / 4 : ℝ) < normalGenerationNumber U → U = ⊤)
    (hW : ∃ W : Subgroup Q, W.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber W) :
    Group.rank Q = Group.rank G := by
  obtain ⟨W, hWn, hW⟩ := hW
  have : Group.IsNilpotent Q := Group.nilpotent_of_surjective f hf
  rw [← normalGenerationNumber_top_eq_rank (G := Q), ← normalGenerationNumber_top_eq_rank (G := G)]
  -- `Q` is the image of `G`, so `d_Q(Q) ≤ d_G(G)`.
  have hle : normalGenerationNumber (⊤ : Subgroup Q) ≤ normalGenerationNumber (⊤ : Subgroup G) := by
    have h := normalGenerationNumber_map_le f hf (⊤ : Subgroup G)
    rwa [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf] at h
  -- If `d_Q(Q) < d_G(G) ≤ n / 4 + 1`, then every normal subgroup of `Q` needs at most `n / 4`
  -- normal generators, against `W`.
  refine le_antisymm hle (not_lt.mp fun hlt => absurd hW (not_lt.mpr ?_))
  by_cases hWt : W = ⊤
  · subst hWt
    have hG1 := hG.2 ⊤ inferInstance
    have hlt' : (normalGenerationNumber (⊤ : Subgroup Q) : ℝ) + 1 ≤
        normalGenerationNumber (⊤ : Subgroup G) := by exact_mod_cast hlt
    push_cast at hG1
    linarith
  · -- The preimage of a proper `W` is a proper normal subgroup of `G`.
    have hWc : W.comap f ≠ ⊤ := fun h => hWt (by
      rw [← map_comap_eq_self_of_surjective hf W, h, ← MonoidHom.range_eq_map,
        MonoidHom.range_eq_top.mpr hf])
    have hWn' := hWn.comap f
    have hpre : (normalGenerationNumber (W.comap f) : ℝ) ≤ n / 4 :=
      not_lt.mp fun h => hWc (hU _ hWn' h)
    refine le_trans (Nat.cast_le.mpr ?_) hpre
    calc normalGenerationNumber W = normalGenerationNumber ((W.comap f).map f) := by
          rw [map_comap_eq_self_of_surjective hf]
      _ ≤ normalGenerationNumber (W.comap f) := normalGenerationNumber_map_le f hf (W.comap f)

end Erdos1162
