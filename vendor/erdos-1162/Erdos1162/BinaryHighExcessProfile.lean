module

public import Erdos1162.BinaryPositiveDegreeAssembly
import Erdos1162.DegreeEightOrdinaryRank
import Mathlib.Tactic

/-!
# Excess classification at degrees 16 and 32 from proper saving

At degree `n = 4q` with `n = 16` or `n = 32`, the excess classification
`ExcessClassificationAtDegree n` follows from two inputs for transitive 2-groups `G` of degree `n`:
every normal subgroup has at most `q + 2` normal generators, and a proper normal subgroup with at
least `q + 1` normal generators forces `q + 2 ≤ Group.rank G` (`excessProfile_of_proper_saving`).
-/

public section

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

/-- At degrees sixteen and thirty-two the quarter-plus-two ceiling and the
proper-normal saving give the exact excess alternatives. -/
theorem excessProfile_of_proper_saving {n q : ℕ} (hn : n = 16 ∨ n = 32) (hq : n = 4*q)
    (hceiling : ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
      IsPretransitive G (Fin n) → ∀ (N : Subgroup G) [N.Normal], normalGenerationNumber N ≤ q+2)
    (hsave : ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
      IsPretransitive G (Fin n) → ∀ (N : Subgroup G) [N.Normal],
      N ≠ ⊤ → q+1 ≤ normalGenerationNumber N → q+2 ≤ Group.rank G) : ExcessClassificationAtDegree n := by
  intro G hG htrans hhigh
  let hpre : IsPretransitive G (Fin n) := ⟨htrans⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  have hquarter : (n : ℝ)/4 = q := by rw [hq,Nat.cast_mul]; norm_num
  have hn32 : n ≤ 32 := by omega
  have he2 : n = 8 ∨ n = 16 ∨ n = 32 := Or.inr hn
  by_cases htwo : ∃ N : Subgroup G, N.Normal ∧ normalGenerationNumber N = q+2
  · refine ⟨2,Or.inr rfl,⟨?_,?_⟩,hn32,by intro h; omega,fun _ => he2⟩
    · obtain ⟨N,hN,hNrank⟩ := htwo
      exact ⟨N,hN,by rw [hquarter,hNrank,Nat.cast_add]⟩
    · intro N hN
      let : N.Normal := hN
      rw [hquarter]
      exact_mod_cast hceiling G hG hpre N
  · have hOne (N : Subgroup G) [N.Normal] : normalGenerationNumber N ≤ q+1 := by
      have hup := hceiling G hG hpre N
      have hne : normalGenerationNumber N ≠ q+2 := fun h => htwo ⟨N,inferInstance,h⟩
      omega
    refine ⟨1,Or.inl rfl,⟨?_,?_⟩,hn32,?_,fun _ => he2⟩
    · obtain ⟨N,hN,hNrank⟩ := hhigh
      let : N.Normal := hN
      rw [hquarter] at hNrank
      have hlo : q < normalGenerationNumber N := by exact_mod_cast hNrank
      have hup := hOne N
      have he : normalGenerationNumber N = q+1 := by omega
      exact ⟨N,hN,by rw [hquarter,he,Nat.cast_add]⟩
    · intro N hN
      let : N.Normal := hN
      rw [hquarter]
      exact_mod_cast hOne N
    · intro _ N hN hNrank
      let : N.Normal := hN
      by_contra hproper
      rw [hquarter] at hNrank
      have hlo : q < normalGenerationNumber N := by exact_mod_cast hNrank
      have hwhole := hOne (⊤ : Subgroup G)
      rw [normalGenerationNumber_top_eq_rank] at hwhole
      have hsix := hsave G hG hpre N hproper hlo
      omega

/-- info: 'Erdos1162.BinaryNormalF.excessProfile_of_proper_saving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms excessProfile_of_proper_saving

end Erdos1162.BinaryNormalF
