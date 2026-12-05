module

public import Erdos1162.BoundedBinaryOrbitCount
public import Erdos1162.ChainSystem
public import Erdos1162.NormalGenerationNumberBound
public import Erdos1162.SubgroupSignature
public import Erdos1162.TableauCount
public import Erdos1162.TableauEnergy
import Mathlib.Tactic.Positivity

/-!
# Tableau count of nilpotent subdirect products

Let `F i` be `t` finite nilpotent factors with positive integer weights `w_i`, where
`|F i| ≤ 2^(w_i)`, `|F i| ≤ K` and `log₂|F i| ≤ B`. If each normal subgroup of `F i` needs at most
`w_i/4` ambient normal generators, `card_subdirectFamily_le_quarter` bounds the number of subdirect
products by `t!(t+1)^((2^K)t) · 2^((∑_i w_i)²/16 + tB²)`. The factor `t!(t+1)^((2^K)t)` bounds the
number of occupied tableau menus.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace Erdos1162.QuarterTableauSubdirectCount


/-- The tableau menu selected for one nilpotent subdirect product has at most
`2 ^ ((∑ w)² / 16 + t B²)` members when every normal subgroup of a factor needs at
most a quarter of its weight in normal generators. -/
private theorem menuFamily_card_le_quarter {t : ℕ} (G : Fin t → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (w : Fin t → ℕ) (S : OddSubdirectFamily G) (β : ℝ)
    (hwpos : ∀ i, 0 < w i)
    (hlogw : ∀ i, Real.logb 2 (Nat.card (G i)) ≤ (w i : ℝ))
    (hβ : ∀ i, Real.logb 2 (Nat.card (G i)) ≤ β)
    (hgen : ∀ i (N : Subgroup (G i)), N.Normal → (normalGenerationNumber N : ℝ) ≤ (w i : ℝ) / 4) :
    (Nat.card ((signature S.1 w).2.tableauFamily (signature S.1 w).1) : ℝ) ≤
      (2 : ℝ) ^ ((∑ i, (w i : ℝ)) ^ 2 / 16 + (t : ℝ) * β ^ 2) := by
  let σ := (signature S.1 w).1
  let C := (signature S.1 w).2
  let γ := densitySequence S.1 w σ
  let ν : Fin t → ℝ := fun j => (w (σ j) : ℝ)
  let d : Fin t → ℝ := fun k => (normalGenerationNumber (C.chain (σ k) k) : ℝ)
  have hlogw' : ∀ i, Real.logb 2 (Nat.card (G i)) ≤ 1 * w i := fun i => by
    rw [one_mul]
    exact hlogw i
  have hγ0 : ∀ k, 0 ≤ γ k := densitySequence_nonneg S.1 w σ
  have hγ1 : ∀ k, γ k ≤ 1 := densitySequence_le S.1 hwpos hlogw' σ
  have hγmono : Monotone γ := (isDensityOrder_densityOrder S.1 w).monotone_densitySequence hwpos
  -- The diagonal entries of the chosen tableau are normal.
  have hd : ∀ k, d k ≤ ν k / 4 := fun k =>
    hgen (σ k) (C.chain (σ k) k) (signature_chain_normal (H := S.1) S.2.1 w (σ k) k)
  have hentropy := card_tableauFamily_le_two_rpow (fun k => C.chain (σ k) k)
    (fun k j => C.chain (σ j) k) γ ν
    (fun _ _ hjk => logb_card_signature_chain_le_densitySequence_mul S.1 hwpos hjk)
    (logb_card_signature_chain_eq_densitySequence_mul S.1 hwpos)
  have hcost : ∑ k, 1 * γ k * ν k * d k ≤ (t : ℝ) * β ^ 2 := by
    have h := sum_logb_card_mul_normalGenerationNumber_le (fun k => C.chain (σ k) k)
      (fun k => hβ (σ k))
    rw [Fintype.card_fin] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
    rw [one_mul]
    exact congrArg (· * d k) (logb_card_signature_chain_eq_densitySequence_mul S.1 hwpos k).symm
  have hsum := sum_le_mul_add_of_tableauEnergy_le zero_le_one hcost
    (tableauEnergy_le_sq_div_sixteen hγ0 hγ1 (fun j => Nat.cast_nonneg _) hγmono hd)
  simp only [one_mul] at hsum
  have hperm : ∑ j, ν j = ∑ i : Fin t, (w i : ℝ) := Equiv.sum_comp σ (fun i => (w i : ℝ))
  rw [hperm] at hsum
  exact hentropy.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hsum)

/-- Subdirect products of finite nilpotent factors whose normal subgroups need at
most a quarter of the weight in normal generators are counted by the occupied
tableau menus times `2 ^ ((∑ w)² / 16 + t B²)`. -/
theorem card_subdirectFamily_le_quarter {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]
    [∀ i, Finite (F i)] (weight : Fin t → ℕ) [∀ i, Group.IsNilpotent (F i)] (B : ℝ) (K : ℕ)
    (hpos : ∀ i, 0 < weight i) (hcard : ∀ i, Nat.card (F i) ≤ 2 ^ weight i)
    (hB : ∀ i, Real.logb 2 (Nat.card (F i)) ≤ B) (hK : ∀ i, Nat.card (F i) ≤ K)
    (hgen : ∀ i (N : Subgroup (F i)), N.Normal → (normalGenerationNumber N : ℝ) ≤ (weight i : ℝ) / 4) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤ (t.factorial * (t + 1) ^ ((2 ^ K) * t) : ℕ) *
      (2 : ℝ) ^ ((∑ i, (weight i : ℝ)) ^ 2 / 16 + (t : ℝ) * B ^ 2) := by
  have hlogw : ∀ i, Real.logb 2 (Nat.card (F i)) ≤ (weight i : ℝ) := by
    intro i
    have hpos' : (0 : ℝ) < Nat.card (F i) := by exact_mod_cast Nat.card_pos
    rw [Real.logb_le_iff_le_rpow one_lt_two hpos', Real.rpow_natCast]
    exact_mod_cast hcard i
  have hbound0 : 0 ≤ (2 : ℝ) ^ ((∑ i, (weight i : ℝ)) ^ 2 / 16 + (t : ℝ) * B ^ 2) := by
    positivity
  -- Every subdirect product of nilpotent factors is nilpotent.
  have hinj : Nat.card (SubdirectFamily F) ≤ Nat.card (OddSubdirectFamily F) :=
    Nat.card_le_card_of_injective (fun S => ⟨S.val, S.property, inferInstance⟩)
      (fun S T h => by
        have hval := congrArg (fun x : OddSubdirectFamily F => x.val) h
        exact Subtype.ext hval)
  have hcount := card_oddSubdirectFamily_le_of_card_tableauFamily_le hK weight hbound0
    (fun S => menuFamily_card_le_quarter F weight S B hpos hlogw hB hgen)
  exact_mod_cast (Nat.cast_le.mpr hinj).trans hcount

end Erdos1162.QuarterTableauSubdirectCount
