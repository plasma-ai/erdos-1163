module

public import Erdos1162.MultiplicativeShortOrbitComparison
public import Erdos1162.OrbitDeletion
public import Erdos1162.OrbitFibreMoment
public import Erdos1162.RemainderCount
import Mathlib.Tactic

/-!
# Cold comparison for marked local actions

Fix `v ≤ w` and nonnegative constants `D` and `a` with `a + 1/16 ≤ ⌊(w-v)/2⌋/4`. Suppose that on
each cold exterior `J ≤ S_b`, the orbit quotient map count to `U ≤ S_w` is at most `D·2^{ab}` times
the count to `V ≤ S_v`. Then `local_action_cold_ratio_eventually` bounds the family ratio for
subgroups inducing `U` with a cold exterior, for all large `b`, by `K·2^{-b/64}` times the subgroup
count ratio at `b+v`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

/-- Compare the exact marked cold portion to the ordinary count retaining the
shorter comparator labels. -/
theorem local_action_cold_ratio_eventually {w v : ℕ} (hv : v ≤ w)
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v)))
    (Cold : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (D a : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hgap : a+1/16 ≤ ((((w-v)/2:ℕ):ℝ)/4))
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Cold b J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤ D*(2:ℝ)^(a*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
        Cold b (inducedExterior u U ⟨H,hu⟩)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+v) := by
  classical
  obtain ⟨K,hK,hbudget⟩ := shifted_short_orbit_pointing_budget hv D a (1/32)
    hD ha (by norm_num) (by linarith only [hgap])
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hbudget
  let Short := {J : Subgroup (Perm (Fin b)) // Cold b J}
  let : Fintype Short := Fintype.ofFinite _
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail : (∑ J : Short, (Nat.card (OrbitQuotientMap J.val V):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    let e : Short ↪ Subgroup (Perm (Fin b)) := ⟨Subtype.val,Subtype.val_injective⟩
    have hall : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤
        Nat.card (Subgroup (Perm (Fin (b+v)))) := by
      have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
          Nat.card (Subgroup (Perm (Fin (b+v)))) := by
        have hm := orbitQuotientMap_tail_le b v 0 0 V
        rw [show b+(0+1)*v = b+v by omega] at hm
        simpa only [pow_zero,zero_le,ite_true,one_mul] using hm
      exact_mod_cast h
    calc
      _ = ∑ J ∈ (Finset.univ : Finset Short).map e, (Nat.card (OrbitQuotientMap J V):ℝ) := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)).trans hall
  have htotal : (∑ J : Short, (Nat.card (OrbitQuotientMap J.val U):ℝ)) ≤
      D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    calc
      _ ≤ ∑ J : Short, D*(2:ℝ)^(a*b)*Nat.card (OrbitQuotientMap J.val V) :=
        Finset.sum_le_sum (fun J _ => hcomp b J.val J.property)
      _ = D*(2:ℝ)^(a*b)*∑ J : Short, (Nat.card (OrbitQuotientMap J.val V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        Cold b (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, ∃ hu : InducesLocalAction H u U,
          Cold b (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*∑ J : Short, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_over_le_sum b w U (Cold b)
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark (subgroupCountBenchmark_pos _).le).trans
  simpa only [mul_assoc, show (1/32:ℝ)/2=1/64 by norm_num, subgroupFamilyRatio,
    Nat.card_subtype_true] using hbudget

end Erdos1162

/-- info: 'Erdos1162.local_action_cold_ratio_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.local_action_cold_ratio_eventually
