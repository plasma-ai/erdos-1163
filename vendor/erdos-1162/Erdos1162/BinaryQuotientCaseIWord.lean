module

public import Erdos1162.MixedAbelianQuotientWord
public import Erdos1162.QuarterTableauSubdirectCount
public import Erdos1162.PermutationSylow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Terminal Case-I estimate for quotient words

Let `U i` be 2-groups of permutation degrees `0 < n i ≤ C`, with surjections onto groups `F i` and
total degree `b = ∑ i, n i ≥ 1`. Assume every normal subgroup of each nonabelian quotient group
`F i` needs at most `(n i)/4` ambient normal generators. The number of subgroups of the product of
the `F i` projecting onto every factor is at most `2^(b²/16 + (3 + 2^(2^C) + C²) * b * log₂(b+2))`
(`card_subdirect_caseI`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators

namespace Erdos1162.AbelianQuotientWord

private theorem card_binary_perm_group_le {n : ℕ} (U : Subgroup (Equiv.Perm (Fin n)))
    (hU : IsPGroup 2 U) : Nat.card U ≤ 2 ^ n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP⟩ := hU.exists_le_sylow
  exact (Subgroup.card_le_of_le hP).trans (card_permutation_sylow_le_two_pow n 2 P)

private theorem menu_cost_le (s b K : ℕ) (hsb : s ≤ b) :
    ((s.factorial * (s + 1) ^ ((2 ^ K) * s) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((1 + 2 ^ K : ℕ) * (b : ℝ) * Real.logb 2 ((b : ℝ) + 2)) := by
  have hNat : s.factorial * (s + 1) ^ ((2 ^ K) * s) ≤ (b + 2) ^ ((1 + 2 ^ K) * b) := by
    calc
      _ ≤ (b + 2) ^ s * (b + 2) ^ ((2 ^ K) * s) := Nat.mul_le_mul
        (s.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
      _ = (b + 2) ^ ((1 + 2 ^ K) * s) := by rw [add_mul, one_mul, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hsb)
  apply (show ((s.factorial * (s + 1) ^ ((2 ^ K) * s) : ℕ) : ℝ) ≤
    ((b : ℝ) + 2) ^ ((1 + 2 ^ K) * b : ℕ) by exact_mod_cast hNat).trans_eq
  have hlog : (2 : ℝ) ^ Real.logb 2 ((b : ℝ) + 2) = (b : ℝ) + 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  calc
    _ = ((2 : ℝ) ^ Real.logb 2 ((b : ℝ) + 2)) ^ ((1 + 2 ^ K) * b : ℕ) := by rw [hlog]
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

/-- The terminal Case-I estimate for an actual quotient word with physical
width at most `C`. Only its nonabelian columns require the quarter bound. -/
theorem card_subdirect_caseI (n : Fin t → ℕ) (C : ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i))
    (hpos : ∀ i, 0 < n i) (hcut : ∀ i, n i ≤ C)
    (hquarter : ∀ (i : NonabelianIndex F) (N : Subgroup (F i.val)), N.Normal →
      (normalGenerationNumber N : ℝ) ≤ (n i.val : ℝ) / 4)
    {b : ℕ} (hb : 1 ≤ b) (hdeg : (∑ i, n i) = b) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + ((3 + 2 ^ (2 ^ C) + C ^ 2 : ℕ) : ℝ) * b *
        Real.logb 2 ((b : ℝ) + 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a := abelianDegree F n
  let k := nonabelianDegree F n
  let L := Real.logb 2 ((b : ℝ) + 2)
  let I := NonabelianIndex F
  let s := Fintype.card I
  let e : Fin s ≃ I := (Fintype.equivFin I).symm
  let V (j : Fin s) := F (e j).val
  let m (j : Fin s) := n (e j).val
  let E : (∀ i : I, F i.val) ≃* (∀ j : Fin s, V j) :=
    reordering (fun i : I => F i.val) e
  let reindex (P : NonabelianWord F) : SubdirectFamily V := by
    refine ⟨P.val.map E.toMonoidHom, ?_⟩
    intro j y
    obtain ⟨x, hx⟩ := P.property (e j) y
    exact ⟨⟨E x.val, Subgroup.mem_map_of_mem E.toMonoidHom x.property⟩, hx⟩
  have hinj : Function.Injective reindex := by
    intro P Q h
    exact Subtype.ext (Subgroup.map_injective (f := E.toMonoidHom) E.injective (congrArg Subtype.val h))
  have hok (j : Fin s) : Nat.card (V j) ≤ 2 ^ m j :=
    (Nat.card_le_card_of_surjective (q (e j).val) (hq (e j).val)).trans
      (card_binary_perm_group_le (U (e j).val) (hU (e j).val))
  have hK (j : Fin s) : Nat.card (V j) ≤ 2 ^ C :=
    (hok j).trans (Nat.pow_le_pow_right (by decide) (hcut (e j).val))
  have hlog (j : Fin s) : Real.logb 2 (Nat.card (V j)) ≤ (C : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) ?_).mpr
    · rw [Real.rpow_natCast]
      exact_mod_cast hK j
    · exact_mod_cast (Nat.card_pos (α := V j))
  let (j : Fin s) : Group.IsNilpotent (V j) :=
    ((hU (e j).val).of_surjective (q (e j).val) (hq (e j).val)).isNilpotent
  have htab := QuarterTableauSubdirectCount.card_subdirectFamily_le_quarter V m (C : ℝ) (2 ^ C)
    (fun j => hpos (e j).val) hok hlog hK (fun j => hquarter (e j))
  have hsum : (∑ j : Fin s, m j) = k := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hsumR : (∑ j : Fin s, (m j : ℝ)) = (k : ℝ) := by exact_mod_cast hsum
  rw [hsumR] at htab
  have hAK : a + k = b := (abelianDegree_add_nonabelianDegree F n).trans hdeg
  have hsk : s ≤ k := by
    rw [← hsum]
    calc
      s = ∑ _ : Fin s, (1 : ℕ) := by simp
      _ ≤ ∑ j : Fin s, m j := Finset.sum_le_sum fun j _ => hpos (e j).val
  have hsb : s ≤ b := hsk.trans (by omega)
  have hsbR : (s : ℝ) ≤ b := by exact_mod_cast hsb
  have hdiag := mul_le_mul_of_nonneg_right hsbR (sq_nonneg (C : ℝ))
  let ε : ℝ := (1 + 2 ^ (2 ^ C) : ℕ) * (b : ℝ) * L + (b : ℝ) * (C : ℝ) ^ 2
  have hphysical : (Nat.card (NonabelianWord F) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / 16 + ε) := by
    apply (show (Nat.card (NonabelianWord F) : ℝ) ≤ Nat.card (SubdirectFamily V) by
      exact_mod_cast Nat.card_le_card_of_injective reindex hinj).trans
    apply htab.trans
    apply (mul_le_mul_of_nonneg_right (menu_cost_le s b (2 ^ C) hsb) (by positivity)).trans
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [ε, L]
    linarith only [hdiag]
  have h := card_subdirect_le_of_nonabelian_count F n U hU q hq hquarter hphysical
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have haR : (a : ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_one]
    linarith
  have hBL : (b : ℝ) ≤ (b : ℝ) * L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg b)
  have hcost := mul_le_mul_of_nonneg_right hBL (sq_nonneg (C : ℝ))
  have hsumAll : (∑ i, (n i : ℝ)) = (b : ℝ) := by exact_mod_cast hdeg
  rw [hsumAll] at h
  apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  change (b : ℝ) ^ 2 / 16 + ε + (a : ℝ) + 1 ≤
    (b : ℝ) ^ 2 / 16 + ((3 + 2 ^ (2 ^ C) + C ^ 2 : ℕ) : ℝ) * b * L
  dsimp [ε]
  push_cast
  nlinarith only [hcost, hBL, haR, hbR]

end Erdos1162.AbelianQuotientWord
