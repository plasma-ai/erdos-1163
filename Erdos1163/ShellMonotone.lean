module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellFounded

/-!
# Counting weakly decreasing exponent lists

Defines `monotoneLists M K`, the weakly decreasing lists of length `M` with entries at most `K`, and
shows there are at most `choose (M + K) K` of them (`card_monotoneLists_le`). Subtracting each entry
from `K` and adding its index gives an increasing enumeration of an `M`-element subset of the first
`M + K` naturals.
-/

@[expose] public section

namespace Erdos1163

/-- Weakly decreasing lists of length `M` with entries at most `K`. -/
noncomputable def monotoneLists (M K : ℕ) : Finset (Fin M → ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin M → Fin (K + 1))).image
    (fun f i => (f i : ℕ))).filter Antitone

@[simp] theorem mem_monotoneLists {M K : ℕ} {f : Fin M → ℕ} :
    f ∈ monotoneLists M K ↔ Antitone f ∧ ∀ i, f i ≤ K := by
  classical
  rw [monotoneLists, Finset.mem_filter]
  constructor
  · rintro ⟨h, hanti⟩
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hanti, fun i => Nat.le_of_lt_succ (g i).isLt⟩
  · rintro ⟨hanti, hbound⟩
    exact ⟨Finset.mem_image.mpr ⟨fun i => ⟨f i, Nat.lt_succ_of_le (hbound i)⟩,
      Finset.mem_univ _, rfl⟩, hanti⟩

/-- Subtracting each entry from `K` and adding its index gives an increasing
enumeration of an `M`-element subset of the first `M + K` naturals. -/
theorem card_monotoneLists_le (M K : ℕ) :
    (monotoneLists M K).card ≤ (M + K).choose K := by
  classical
  let code (f : Fin M → ℕ) (i : Fin M) := i.val + (K - f i)
  let slots (f : Fin M → ℕ) := Finset.univ.image (code f)
  have increasing {f : Fin M → ℕ} (hf : Antitone f) : StrictMono (code f) := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le hij (Nat.sub_le_sub_left (hf hij.le) _)
  have bound : (monotoneLists M K).card ≤ ((Finset.range (M + K)).powersetCard M).card := by
    apply Finset.card_le_card_of_injOn slots
    · intro f hf
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Nat.add_lt_add_of_lt_of_le i.isLt (Nat.sub_le _ _))
      · change (Finset.univ.image (code f)).card = M
        rw [Finset.card_image_of_injective _ (increasing (mem_monotoneLists.mp hf).1).injective]
        simp
    · intro f hf g hg hfg
      have hrange : Set.range (code f) = Set.range (code g) := by
        simpa only [slots, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
          congrArg (fun s : Finset ℕ => (s : Set ℕ)) hfg
      obtain ⟨hfa, hfb⟩ := mem_monotoneLists.mp hf
      obtain ⟨hga, hgb⟩ := mem_monotoneLists.mp hg
      have hcode := ((increasing hfa).range_inj_of_wellFoundedLT (increasing hga)).mp hrange
      funext i
      have heq := congrFun hcode i
      dsimp [code] at heq
      have := hfb i
      have := hgb i
      omega
  simpa only [Finset.card_powersetCard, Finset.card_range, Nat.choose_symm_add (a := M)] using bound

end Erdos1163
