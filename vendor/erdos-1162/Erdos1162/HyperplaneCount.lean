module

public import Erdos1162.SubspaceCount
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Binary subspaces inside a hyperplane

A subspace `T` of `(ZMod 2)^R` contains as many rank-`k` subspaces as the standard space of its
dimension (`rankCount_in_subspace`), and `binaryRankCount d k·2^k ≤ binaryRankCount (d+1) k` for
`k ≤ d` (`binaryRankCount_succ_ambient`). Hence at most a fraction `2^{-k}` of the rank-`k` binary
subspaces lie in the kernel of a nonzero linear form (`rankCount_in_ker_le`).
-/

@[expose] public section

namespace Erdos1162

/-- A subspace of dimension `d` has the same number of rank-`k` subspaces as the
standard binary vector space of dimension `d`. -/
theorem rankCount_in_subspace (R k : ℕ) (T : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) //
      Module.finrank (ZMod 2) S = k ∧ S ≤ T} =
      binaryRankCount (Module.finrank (ZMod 2) T) k := by
  let d := Module.finrank (ZMod 2) T
  let e : T ≃ₗ[ZMod 2] (Fin d → ZMod 2) := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  let a := Submodule.MapSubtype.orderIso T
  let b := Submodule.orderIsoMapComap e
  let q := a.symm.trans b
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight (fun _ => and_comm)).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun S => S ≤ T)
    (fun S => Module.finrank (ZMod 2) S = k)).symm.trans ?_
  apply Equiv.subtypeEquiv q.toEquiv
  intro S
  have hk : Module.finrank (ZMod 2) (q S) = Module.finrank (ZMod 2) S.1 := by
    change Module.finrank (ZMod 2) ((S.1.comap T.subtype).map e.toLinearMap) = _
    rw [e.finrank_map_eq]
    exact (Submodule.comapSubtypeEquivOfLe S.2).finrank_eq
  rw [show Module.finrank (ZMod 2) (q.toEquiv S) = _ from hk]

/-- Raising the ambient dimension by one gives at least two choices per basis vector. -/
theorem binaryRankCount_succ_ambient (d k : ℕ) (hk : k ≤ d) :
    binaryRankCount d k * 2 ^ k ≤ binaryRankCount (d + 1) k := by
  have hp : 0 < ∏ i : Fin k, (2 ^ k - 2 ^ i.val : ℕ) := by
    apply Finset.prod_pos
    intro i _
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_right_comm, binaryRankCount_frames d k hk,
    binaryRankCount_frames (d + 1) k (hk.trans d.le_succ)]
  calc
    (∏ i : Fin k, (2 ^ d - 2 ^ i.val : ℕ)) * 2 ^ k =
        ∏ i : Fin k, ((2 ^ d - 2 ^ i.val) * 2 : ℕ) := by
      simp [Finset.prod_mul_distrib]
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro i _
      rw [pow_succ, Nat.sub_mul]
      exact Nat.sub_le_sub_left (by omega) _

/-- At most a fraction `2⁻ᵏ` of rank-`k` binary subspaces lie in a fixed hyperplane. -/
theorem rankCount_in_ker_le (R k : ℕ) (g : (Fin R → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hg : g ≠ 0) :
    Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) //
      Module.finrank (ZMod 2) S = k ∧ S ≤ LinearMap.ker g} * 2 ^ k ≤ binaryRankCount R k := by
  let d := Module.finrank (ZMod 2) (LinearMap.ker g)
  have hd : d + 1 = R := by simpa [d] using Module.Dual.finrank_ker_add_one_of_ne_zero hg
  rw [rankCount_in_subspace]
  change binaryRankCount d k * 2 ^ k ≤ binaryRankCount R k
  by_cases hk : k ≤ d
  · simpa only [hd] using binaryRankCount_succ_ambient d k hk
  · have : IsEmpty {S : Submodule (ZMod 2) (Fin d → ZMod 2) // Module.finrank (ZMod 2) S = k} :=
      ⟨fun S => hk (by simpa [← S.2] using S.1.finrank_le)⟩
    simp [binaryRankCount, Nat.card_of_isEmpty]

end Erdos1162
