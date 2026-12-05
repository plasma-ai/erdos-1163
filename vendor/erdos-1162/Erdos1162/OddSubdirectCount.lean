module

public import Erdos1162.BoundedOddNilpotentCount
public import Erdos1162.SubgroupSignature
public import Erdos1162.TableauCount
public import Erdos1162.TransitivePGroupNormalGeneration
import Erdos1162.NormalGenerationNumberBound
import Erdos1162.OddTransitiveDegree
import Erdos1162.TableauEnergy
import Erdos1162.TransitiveNilpotentOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Nilpotent subdirect products of transitive nilpotent groups of odd order.

For `i < t` let `U_i ≤ Sym(X_i)` be a transitive nilpotent group of odd order on a finite
nonempty set, with `log₂ |U_i| ≤ B` and `|U_i| ≤ K`. The nilpotent subdirect subgroups of
`∏ i, U_i` number at most `t! (t + 1)^(2^K t) 2^((log₂ 3 / 27) (∑ i, |X_i|)² + t B²)`.

Take the weights `w_i = |X_i|`. Every density is at most `κ = log₂ 3 / 2`, since
`log₂ |U_i| ≤ κ |X_i|`. For a nilpotent subdirect subgroup `H` with signature `q`, the count of
the tableau family `𝓕(q)` in density form has the exponent
`∑_k (c_k ν_k + ∑_{j<k} (c_k - c_j) ν_j) d_k`, where `c` is the density sequence, `ν_k` the weight
at position `k` and `d_k` the normal generation number of the leading image `L_k`. Its diagonal
part `∑_k log₂ |L_k| d_k` is at most `t B²`. Its energy, taken for the densities `c / κ` with
values in `[0, 1]`, is at most `2/27 (∑ i, |X_i|)²`: the normal generation bound for transitive
nilpotent groups of odd order gives `d_k ≤ 2ν_k / 9`, except at the positions of degree three
with `L_k ≠ 1`, where `d_k ≤ 3ν_k / 9`, `|L_k| = 3` and so `c_k / κ = 2 / 3`. Summing over the
signatures gives the count. For sets in `Type` and odd order written `¬ 2 ∣ |U_i|`, this is the
local count bound `OddSubdirectCountBound` of the count of odd nilpotent groups with bounded
orbits. -/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The exponent of the tableau count in density form, for densities `c` with values in
`[0, log₂ 3 / 2]`, nondecreasing and equal to `log₂ 3 / 3` on a set `Z` of positions, weights
`ν ≥ 0`, and `r_k ≤ 2 ν_k / 9 + ν_k / 9 [k ∈ Z]`: if the diagonal part `∑_k c_k ν_k r_k` is at
most `X`, then the exponent is at most `log₂ 3 / 27 (∑_k ν_k)² + X`. -/
private theorem sum_le_logb_three_div_twentySeven_mul_sq_add {t : ℕ} (c ν r : Fin t → ℝ)
    (Z : Finset (Fin t)) {X : ℝ} (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ Real.logb 2 3 / 2)
    (hc : Monotone c) (hcZ : ∀ k ∈ Z, c k = Real.logb 2 3 / 3) (hν : ∀ k, 0 ≤ ν k)
    (hr : ∀ k, r k ≤ 2 / 9 * ν k + 1 / 9 * ν k * if k ∈ Z then 1 else 0)
    (hX : ∑ k, c k * ν k * r k ≤ X) :
    ∑ k, (c k * ν k + ∑ j ∈ Finset.univ.filter (· < k), (c k - c j) * ν j) * r k ≤
      Real.logb 2 3 / 27 * (∑ k, ν k) ^ 2 + X := by
  have hl : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two (by norm_num)
  have hκ : 0 < Real.logb 2 3 / 2 := by positivity
  -- The normalized densities `c / κ` take values in `[0, 1]` and equal `2 / 3` on `Z`.
  have hcκ : ∀ k, Real.logb 2 3 / 2 * (c k / (Real.logb 2 3 / 2)) = c k :=
    fun k => mul_div_cancel₀ _ hκ.ne'
  have hY := tableauEnergy_le_two_div_twentySeven_mul_sq Z (c := fun k => c k / (Real.logb 2 3 / 2))
    (n := ν) (r := r) (fun k => div_nonneg (hc0 k) hκ.le) (fun k => (div_le_one hκ).mpr (hc1 k)) hν
    (fun _ _ h => div_le_div_of_nonneg_right (hc h) hκ.le)
    (fun k hk => by
      rw [hcZ k hk]
      field_simp) hr
  have h := sum_le_mul_add_of_tableauEnergy_le (C := Real.logb 2 3 / 2)
    (c := fun k => c k / (Real.logb 2 3 / 2)) (n := ν) (r := r) (X := X) hκ.le
    (by simpa only [hcκ] using hX) hY
  simp only [hcκ] at h
  linarith

/-- **Nilpotent subdirect products of transitive nilpotent groups of odd order.** For `i < t` let
`X_i` be a finite nonempty set and `U_i ≤ Sym(X_i)` a transitive nilpotent subgroup of odd order,
and let `B` be real and `K` natural with `log₂ |U_i| ≤ B` and `|U_i| ≤ K` for every `i`. Then the
number of nilpotent subdirect subgroups of `∏ i, U_i` is at most
`t! (t + 1)^(2^K t) 2^((log₂ 3 / 27) (∑ i, |X_i|)² + t B²)`. -/
theorem card_oddSubdirectFamily_le_of_isPretransitive {t : ℕ} {X : Fin t → Type*}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] (U : ∀ i, Subgroup (Perm (X i)))
    (htrans : ∀ i, IsPretransitive (U i) (X i)) (hnil : ∀ i, Group.IsNilpotent (U i))
    (hodd : ∀ i, Odd (Nat.card (U i))) {B : ℝ} {K : ℕ}
    (hB : ∀ i, Real.logb 2 (Nat.card (U i)) ≤ B) (hK : ∀ i, Nat.card (U i) ≤ K) :
    (Nat.card (OddSubdirectFamily fun i => U i) : ℝ) ≤
      t.factorial * (t + 1) ^ (2 ^ K * t) *
        2 ^ (Real.logb 2 3 / 27 * (∑ i, (Nat.card (X i) : ℝ)) ^ 2 + t * B ^ 2) := by
  classical
  have := htrans
  have := hnil
  -- The weights `w_i = |X_i|`.
  obtain ⟨w, hw⟩ : ∃ w : Fin t → ℕ, ∀ i, w i = Nat.card (X i) := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ i, 0 < w i := fun i => (hw i).symm ▸ Nat.card_pos
  -- Every density is at most `log₂ 3 / 2`, by the order bound.
  have hlog : ∀ i, Real.logb 2 (Nat.card (U i)) ≤ Real.logb 2 3 / 2 * w i := fun i => by
    rw [hw i]
    exact logb_card_le_logb_three_div_two_mul_card (G := U i) (Y := X i) (hodd i)
  refine card_oddSubdirectFamily_le_of_card_tableauFamily_le hK w (by positivity) fun H => ?_
  -- The count of the tableau family of the signature, in density form.
  refine (card_tableauFamily_le_two_rpow (A := fun k => U ((signature H.1 w).1 k))
    (fun k => (signature H.1 w).2.chain ((signature H.1 w).1 k) k)
    (fun k j => (signature H.1 w).2.chain ((signature H.1 w).1 j) k)
    (densitySequence H.1 w (signature H.1 w).1) (fun j => (w ((signature H.1 w).1 j) : ℝ))
    (fun k j hjk => logb_card_signature_chain_le_densitySequence_mul H.1 hw0 hjk)
    (fun j => logb_card_signature_chain_eq_densitySequence_mul H.1 hw0 j)).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have hS : ∑ k, (w ((signature H.1 w).1 k) : ℝ) = ∑ i, (Nat.card (X i) : ℝ) := by
    rw [Equiv.sum_comp (signature H.1 w).1 (fun i => (w i : ℝ))]
    simp only [hw]
  rw [← hS]
  have hnormal (k : Fin t) :
      ((signature H.1 w).2.chain ((signature H.1 w).1 k) k).Normal :=
    signature_chain_normal H.2.1 w _ k
  -- The positions of degree three with nontrivial leading image.
  let Z : Finset (Fin t) := Finset.univ.filter fun k =>
    Nat.card (X ((signature H.1 w).1 k)) = 3 ∧
      (signature H.1 w).2.chain ((signature H.1 w).1 k) k ≠ ⊥
  refine sum_le_logb_three_div_twentySeven_mul_sq_add _ _ _ Z
    (densitySequence_nonneg H.1 w _) (densitySequence_le H.1 hw0 hlog _)
    ((isDensityOrder_densityOrder H.1 w).monotone_densitySequence hw0) (fun k hk => ?_)
    (fun k => Nat.cast_nonneg _) (fun k => ?_) ?_
  · -- At a position of degree three with `L_k ≠ 1`, `|L_k| = 3`, so `c_k = log₂ 3 / 3`.
    obtain ⟨h3, hne⟩ := (Finset.mem_filter.mp hk).2
    have hL := logb_card_signature_chain_eq_densitySequence_mul H.1 hw0 k
    rw [card_subgroup_eq_three_of_odd (hodd _) h3 hne, hw, h3] at hL
    push_cast at hL
    linarith
  · -- The normal generation bound for transitive nilpotent groups of odd order.
    have h := normalGenerationNumber_le_two_mul_card_div_nine_add_of_odd
      (G := U ((signature H.1 w).1 k)) (Y := X ((signature H.1 w).1 k)) (hodd _)
      ((signature H.1 w).2.chain ((signature H.1 w).1 k) k)
    by_cases hk : k ∈ Z
    · rw [ite_eq_left (Finset.mem_filter.mp hk).2, ← hw] at h
      rw [ite_eq_left hk]
      linarith
    · rw [ite_eq_right fun h' => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩), ← hw] at h
      rw [ite_eq_right hk]
      linarith
  · -- The diagonal part, by the total diagonal cost.
    have hdiag := sum_logb_card_mul_normalGenerationNumber_le
      (V := fun k => U ((signature H.1 w).1 k))
      (fun k => (signature H.1 w).2.chain ((signature H.1 w).1 k) k) (B := B) fun k => hB _
    rw [Fintype.card_fin] at hdiag
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) hdiag
    rw [logb_card_signature_chain_eq_densitySequence_mul H.1 hw0 k]

/-- **The local count bound.** The proposition `OddSubdirectCountBound` holds: for transitive
nilpotent subgroups `U_i ≤ Sym(X_i)` of odd order, `i < t`, with `X_i` finite nonempty sets in
`Type`, `log₂ |U_i| ≤ B` and `|U_i| ≤ K`, the nilpotent subdirect subgroups of `∏ i, U_i` number
at most `t! (t + 1)^(2^K t) 2^((log₂ 3 / 27) (∑ i, |X_i|)² + t B²)`. -/
theorem oddSubdirectCountBound : OddSubdirectCountBound := by
  intro t X _ _ U htrans hnil hodd B K hB hK
  have h := card_oddSubdirectFamily_le_of_isPretransitive U htrans hnil
    (fun i => Nat.not_even_iff_odd.mp fun he => hodd i (even_iff_two_dvd.mp he)) hB hK
  push_cast
  exact h

end Erdos1162
