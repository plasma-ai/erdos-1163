module

public import Erdos1162.NormalGenerationExcess
public import Erdos1162.QuotientLogarithms
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Erdos1162.DegreeEightTwoGroupExcess

/-! The priority of a normal subgroup.

For a subgroup `G ≤ S_n` and a normal subgroup `N` with quotient `Q = G ⧸ N`, the priority
`p_n(G, N)` is `3` when `Q` is nonabelian, the excess of `G` at degree `n` is two and `n = 8`;
`2` when `Q` is nonabelian, the excess is two and `n ≠ 8`; `1` when `Q` is nonabelian, the excess
is one and some normal subgroup `V` of `Q` has `d_Q(V) > n / 4`; and `0` otherwise. The cases
exclude each other because at most one excess qualifies. For a transitive 2-group of priority
three, `N` is trivial and `F = Q` has `g_Q(F) + 3 z_Q(F) ≤ n / 2` and `z_Q(F) ≤ n / 4`. -/

@[expose] public section

namespace Erdos1162

open Equiv

open scoped Classical in
/-- The priority `p_n(G, N)` of a normal subgroup `N` of a subgroup `G ≤ S_n`, with
`Q = G ⧸ N`: `3` if `Q` is nonabelian, the excess of `G` at degree `n` is two and `n = 8`; `2`
if `Q` is nonabelian, the excess is two and `n ≠ 8`; `1` if `Q` is nonabelian, the excess is
one and some normal subgroup `V` of `Q` has `d_Q(V) > n / 4`; and `0` otherwise. -/
noncomputable def priority (n : ℕ) (G : Subgroup (Perm (Fin n)))
    (N : {N : Subgroup G // N.Normal}) : ℕ :=
  letI := N.2
  if ¬IsMulCommutative (G ⧸ N.1) ∧ HasExcess G n 2 then (if n = 8 then 3 else 2)
  else if ¬IsMulCommutative (G ⧸ N.1) ∧ HasExcess G n 1 ∧
      ∃ V : Subgroup (G ⧸ N.1), V.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber V then 1
  else 0

variable {n : ℕ} {G : Subgroup (Perm (Fin n))}

open scoped Classical in
private theorem priority_mk (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ =
      if ¬IsMulCommutative (G ⧸ N) ∧ HasExcess G n 2 then (if n = 8 then 3 else 2)
      else if ¬IsMulCommutative (G ⧸ N) ∧ HasExcess G n 1 ∧
          ∃ V : Subgroup (G ⧸ N), V.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber V then 1
      else 0 :=
  rfl

/-- The priority is at most three. -/
theorem priority_le_three (N : Subgroup G) [hN : N.Normal] : priority n G ⟨N, hN⟩ ≤ 3 := by
  rw [priority_mk]
  split_ifs <;> omega

/-- The priority is three exactly when `Q = G ⧸ N` is nonabelian, `n = 8`, and the excess of `G`
at degree `n` is two. -/
theorem priority_eq_three_iff (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ = 3 ↔ ¬IsMulCommutative (G ⧸ N) ∧ n = 8 ∧ HasExcess G n 2 := by
  rw [priority_mk]
  split_ifs with hA h8 hB
  · exact ⟨fun _ => ⟨hA.1, h8, hA.2⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2.1 h8⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hA ⟨h.1, h.2.2⟩).elim⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hA ⟨h.1, h.2.2⟩).elim⟩

/-- The priority is two exactly when `Q = G ⧸ N` is nonabelian, `n ≠ 8`, and the excess of `G`
at degree `n` is two. -/
theorem priority_eq_two_iff (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ = 2 ↔ ¬IsMulCommutative (G ⧸ N) ∧ n ≠ 8 ∧ HasExcess G n 2 := by
  rw [priority_mk]
  split_ifs with hA h8 hB
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h8 h.2.1⟩
  · exact ⟨fun _ => ⟨hA.1, h8, hA.2⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hA ⟨h.1, h.2.2⟩).elim⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hA ⟨h.1, h.2.2⟩).elim⟩

/-- The priority is one exactly when `Q = G ⧸ N` is nonabelian, the excess of `G` at degree `n`
is one, and some normal subgroup `V` of `Q` has `d_Q(V) > n / 4`. -/
theorem priority_eq_one_iff (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ = 1 ↔ ¬IsMulCommutative (G ⧸ N) ∧ HasExcess G n 1 ∧
      ∃ V : Subgroup (G ⧸ N), V.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber V := by
  rw [priority_mk]
  split_ifs with hA h8 hB
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (h.2.1.unique hA.2) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (h.2.1.unique hA.2) (by decide)⟩
  · exact ⟨fun _ => hB, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h hB⟩

/-- If the priority is one, the excess of `G` at degree `n` is not two. -/
theorem not_hasExcess_two_of_priority_eq_one (N : Subgroup G) [hN : N.Normal]
    (h1 : priority n G ⟨N, hN⟩ = 1) : ¬HasExcess G n 2 := fun h2 =>
  absurd (((priority_eq_one_iff N).mp h1).2.1.unique h2) (by decide)

/-- The priority is zero exactly when none of the conditions for priorities three, two and one
holds. -/
theorem priority_eq_zero_iff (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ = 0 ↔
      ¬(¬IsMulCommutative (G ⧸ N) ∧ n = 8 ∧ HasExcess G n 2) ∧
        ¬(¬IsMulCommutative (G ⧸ N) ∧ n ≠ 8 ∧ HasExcess G n 2) ∧
        ¬(¬IsMulCommutative (G ⧸ N) ∧ HasExcess G n 1 ∧
          ∃ V : Subgroup (G ⧸ N), V.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber V) := by
  rw [← priority_eq_three_iff, ← priority_eq_two_iff, ← priority_eq_one_iff]
  have := priority_le_three N
  omega

/-- If `Q = G ⧸ N` is abelian, the priority is zero. -/
theorem priority_eq_zero_of_isMulCommutative (N : Subgroup G) [hN : N.Normal]
    [hQ : IsMulCommutative (G ⧸ N)] : priority n G ⟨N, hN⟩ = 0 :=
  (priority_eq_zero_iff N).mpr ⟨fun h => h.1 hQ, fun h => h.1 hQ, fun h => h.1 hQ⟩

/-- If `Q = G ⧸ N` is nonabelian and the priority is zero, the excess of `G` at degree `n` is
not two. -/
theorem not_hasExcess_two_of_priority_eq_zero (N : Subgroup G) [hN : N.Normal]
    (hQ : ¬IsMulCommutative (G ⧸ N)) (h0 : priority n G ⟨N, hN⟩ = 0) : ¬HasExcess G n 2 := by
  intro h2
  obtain ⟨h3, h2', -⟩ := (priority_eq_zero_iff N).mp h0
  by_cases h8 : n = 8
  · exact h3 ⟨hQ, h8, h2⟩
  · exact h2' ⟨hQ, h8, h2⟩

/-- If `Q = G ⧸ N` is nonabelian, the priority is zero and the excess of `G` at degree `n` is
one, then every normal subgroup `V` of `Q` has `d_Q(V) ≤ n / 4`. -/
theorem normalGenerationNumber_le_of_priority_eq_zero (N : Subgroup G) [hN : N.Normal]
    (hQ : ¬IsMulCommutative (G ⧸ N)) (h0 : priority n G ⟨N, hN⟩ = 0) (h1 : HasExcess G n 1) :
    ∀ V : Subgroup (G ⧸ N), V.Normal → (normalGenerationNumber V : ℝ) ≤ n / 4 := by
  intro V hV
  by_contra hlt
  exact ((priority_eq_zero_iff N).mp h0).2.2 ⟨hQ, h1, V, hV, not_le.mp hlt⟩

/-- For a transitive 2-group `G ≤ S_n` and a normal subgroup `N` of priority three, `N` is
trivial. -/
theorem eq_bot_of_priority_eq_three (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin n, ∃ g ∈ G, g x = y)
    (N : Subgroup G) [hN : N.Normal] (h3 : priority n G ⟨N, hN⟩ = 3) : N = ⊥ := by
  obtain ⟨hQ, rfl, hex⟩ := (priority_eq_three_iff N).mp h3
  exact (eq_bot_and_card_center_eq_two_of_hasExcess_two hG hGt hex N hQ).1

/-- For a transitive 2-group `G ≤ S_n` and a normal subgroup `N` of priority three, `F = Q`
with `Q = G ⧸ N` has `g_Q(F) + 3 z_Q(F) ≤ n / 2` and `z_Q(F) ≤ n / 4`. -/
theorem commutatorLog_add_three_mul_centralizerLog_le_of_priority_eq_three (hG : IsPGroup 2 G)
    (hGt : ∀ x y : Fin n, ∃ g ∈ G, g x = y) (N : Subgroup G) [hN : N.Normal]
    (h3 : priority n G ⟨N, hN⟩ = 3) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) + 3 * centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ n / 2 ∧
      centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ n / 4 := by
  obtain ⟨hQ, rfl, hex⟩ := (priority_eq_three_iff N).mp h3
  obtain ⟨hsum, hz⟩ := commutatorLog_add_three_mul_centralizerLog_of_hasExcess_two hG hGt hex N hQ
  rw [Nat.cast_ofNat]
  exact ⟨hsum.le, hz⟩

end Erdos1162
