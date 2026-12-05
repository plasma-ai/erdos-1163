module

public import Erdos1162.NormalGenerationNumber
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Erdos1162.TransitiveGeneration

/-! The normal generation number bounded by the order.

A generating set of a normal subgroup `N` of a finite group `G` normally generates `N` in `G`,
so the normal generation number `d_G(N)` is at most the rank of `N`, which is at most
`log₂ |N|`. Summed over a finite family of subgroups `D i` of finite groups `V i` with
`log₂ |V i| ≤ B`, the terms `log₂ |D i| · d_{V i}(D i)` total at most `|I| B²`. -/

@[expose] public section

namespace Erdos1162

open Subgroup

/-- In a finite group, the normal generation number of a subgroup `N` is at most `log₂ |N|`. -/
theorem normalGenerationNumber_le_logb_card {G : Type*} [Group G] [Finite G] (N : Subgroup G) :
    (normalGenerationNumber N : ℝ) ≤ Real.logb 2 (Nat.card N) := by
  have hlog : 0 ≤ Real.logb 2 (Nat.card N) :=
    Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Nat.card_pos)
  by_cases hN : N.Normal
  · classical
    -- A generating set of `N` normally generates `N` in `G`.
    obtain ⟨S, hS, hgen⟩ := Group.rank_spec N
    let T : Finset G := S.map ⟨N.subtype, N.subtype_injective⟩
    have hT : closure (T : Set G) = N := by
      rw [Finset.coe_map]
      change closure (N.subtype '' (S : Set N)) = N
      rw [← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map, N.range_subtype]
    have hTN : normalClosure (T : Set G) = N := by
      apply le_antisymm
      · exact normalClosure_le_normal fun x hx => hT ▸ subset_closure hx
      · exact hT ▸ closure_le_normalClosure
    have hd : normalGenerationNumber N ≤ Group.rank N :=
      (normalGenerationNumber_le_card hTN).trans_eq ((Finset.card_map _).trans hS)
    exact (Nat.cast_le.mpr hd).trans (rank_le_logb_card N)
  · -- No tuple has normal closure `N`, so `d_G(N) = 0`.
    have hd : normalGenerationNumber N = 0 := by
      refine Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem ?_))
      rintro n ⟨f, hf⟩
      exact hN (hf ▸ normalClosure_normal)
    rw [hd, Nat.cast_zero]
    exact hlog

/-- Let `V i` be finite groups over a finite index type with `log₂ |V i| ≤ B`, and let
`D i ≤ V i` be subgroups. Then `∑_i log₂ |D i| · d_{V i}(D i) ≤ |I| B²`. -/
theorem sum_logb_card_mul_normalGenerationNumber_le {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Group (V i)] [∀ i, Finite (V i)] (D : ∀ i, Subgroup (V i)) {B : ℝ}
    (hB : ∀ i, Real.logb 2 (Nat.card (V i)) ≤ B) :
    ∑ i, Real.logb 2 (Nat.card (D i)) * normalGenerationNumber (D i) ≤
      Fintype.card ι * B ^ 2 := by
  -- Both factors of each term lie in `[0, B]`: `d_{V i}(D i) ≤ log₂ |D i| ≤ log₂ |V i| ≤ B`.
  have hterm : ∀ i ∈ Finset.univ,
      Real.logb 2 (Nat.card (D i)) * normalGenerationNumber (D i) ≤ B ^ 2 := by
    intro i _
    have hDB : Real.logb 2 (Nat.card (D i)) ≤ B :=
      (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Nat.card_pos)
        (Nat.cast_le.mpr (card_le_card_group (D i)))).trans (hB i)
    have hB0 : 0 ≤ B :=
      (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Nat.card_pos)).trans hDB
    rw [sq]
    exact mul_le_mul hDB ((normalGenerationNumber_le_logb_card (D i)).trans hDB)
      (Nat.cast_nonneg _) hB0
  -- A sum of `|I|` terms, each at most `B²`.
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ (B ^ 2) hterm
  rwa [Finset.card_univ, nsmul_eq_mul] at hsum

end Erdos1162
