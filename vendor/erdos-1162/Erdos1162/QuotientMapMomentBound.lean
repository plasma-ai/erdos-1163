module

public import Erdos1162.OrbitFibreMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exterior groups with many quotient maps

Suppose that `s_n ≤ 2 ^ ((1/16 + δ) n ^ 2)` for large `n`, for every `δ > 0`. For `K ≤ S_d` and
`σ > d / 8`, the subgroups `J ≤ S_b` with `|Z_J(K)| ≥ 2 ^ (σ b)` carry a total of at most
`2 ^ ((1/16 - ε) b ^ 2)` quotient maps onto `K` for large `b`, for some `ε > 0`. This follows from
the moment inequality `t ^ q ∑_{|Z_J(K)| ≥ t} |Z_J(K)| ≤ s_(b + (q + 1) d)` with
`t = ⌈2 ^ (σ b)⌉` and `q + 1 = ⌈8 e b / d ^ 2⌉`, where `e = σ - d / 8`.
-/

@[expose] public section

open Equiv Filter

namespace Erdos1162

/-- Over a trivial group there is at most one quotient map. -/
private theorem card_orbitQuotientMap_le_one {J L : Type*} [Group J] [Group L] [Subsingleton L] :
    Nat.card (OrbitQuotientMap J L) ≤ 1 := by
  have : Subsingleton (OrbitQuotientMap J L) := by
    constructor
    rintro ⟨⟨N, hN⟩, ⟨f, hf⟩⟩ ⟨⟨N', hN'⟩, ⟨f', hf'⟩⟩
    obtain rfl : N = N' := N.eq_bot_of_subsingleton.trans N'.eq_bot_of_subsingleton.symm
    obtain rfl : f = f' := by
      ext j
      obtain ⟨l, hl⟩ := QuotientGroup.mk_surjective (f j)
      obtain ⟨l', hl'⟩ := QuotientGroup.mk_surjective (f' j)
      rw [← hl, ← hl', Subsingleton.elim l l']
    rfl
  exact Finite.card_le_one_iff_subsingleton.mpr this

/-- The exponent estimate. Let `Q + 1` lie within one above `x = 8 e B / D ^ 2` and let
`δ (D + 8 e) ^ 2 = 2 e ^ 2`, where `σ = D / 8 + e`. Completing the square in `Q + 1` gives
`(1/16 + δ) (B + (Q + 1) D) ^ 2 - σ B Q ≤ (1/16 - e ^ 2 / D ^ 2) B ^ 2` once `B` is large. -/
private theorem moment_exponent_le {D e σ δ B x Q : ℝ} (hD : 0 < D) (he : 0 < e)
    (hσ : σ = D / 8 + e) (hδ : δ * (D + 8 * e) ^ 2 = 2 * e ^ 2) (hδ0 : 0 < δ) (hB : 1 ≤ B)
    (hx : x = 8 * e * B / D ^ 2) (hQl : x ≤ Q + 1) (hQu : Q + 1 < x + 1)
    (hlarge : (σ + 2 * δ * (D + 8 * e) + D ^ 2 / 16 + δ * D ^ 2) * D ^ 2 / e ^ 2 ≤ B) :
    (1 / 16 + δ) * (B + (Q + 1) * D) ^ 2 - σ * B * Q ≤ (1 / 16 - e ^ 2 / D ^ 2) * B ^ 2 := by
  have hD2 : 0 < D ^ 2 := by positivity
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  -- Completing the square in `Q + 1`.
  have hsquare : (B + (Q + 1) * D) ^ 2 / 16 - σ * B * Q =
      (1 / 16 - 4 * (e ^ 2 / D ^ 2)) * B ^ 2 + D ^ 2 / 16 * (Q + 1 - x) ^ 2 + σ * B := by
    rw [hσ, hx]
    field_simp
    ring
  have hgap : D ^ 2 / 16 * (Q + 1 - x) ^ 2 ≤ D ^ 2 / 16 :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
  -- The `δ` term grows like `2 e ^ 2 / D ^ 2 * B ^ 2`.
  have hsum0 : 0 ≤ B + (Q + 1) * D := by
    have := mul_nonneg (hx0.trans hQl) hD.le
    linarith
  have hsum : B + (Q + 1) * D ≤ B + (x + 1) * D := by
    have := mul_le_mul_of_nonneg_right hQu.le hD.le
    linarith
  have hδsq : δ * (B + (Q + 1) * D) ^ 2 ≤ δ * (B + (x + 1) * D) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum 2) hδ0.le
  have hδexp : δ * (B + (x + 1) * D) ^ 2 =
      2 * (e ^ 2 / D ^ 2) * B ^ 2 + 2 * δ * (D + 8 * e) * B + δ * D ^ 2 := by
    have hshift : B + (x + 1) * D = B * (D + 8 * e) / D + D := by
      rw [hx]
      field_simp
      ring
    have hδ' : δ * (D + 8 * e) ^ 2 / D ^ 2 = 2 * (e ^ 2 / D ^ 2) := by rw [hδ, mul_div_assoc]
    rw [hshift, ← hδ']
    field_simp
    ring
  -- The linear terms are at most `e ^ 2 / D ^ 2 * B ^ 2` for large `B`.
  have hCB : (σ + 2 * δ * (D + 8 * e) + D ^ 2 / 16 + δ * D ^ 2) * D ^ 2 ≤ B * e ^ 2 :=
    (div_le_iff₀ (by positivity)).mp hlarge
  have hCB' : σ + 2 * δ * (D + 8 * e) + D ^ 2 / 16 + δ * D ^ 2 ≤ e ^ 2 / D ^ 2 * B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD2]
    linarith
  have hCBB := mul_le_mul_of_nonneg_right hCB' (by linarith : (0 : ℝ) ≤ B)
  have hconst : D ^ 2 / 16 + δ * D ^ 2 ≤ (D ^ 2 / 16 + δ * D ^ 2) * B :=
    le_mul_of_one_le_right (by positivity) hB
  linarith

/-- Suppose that for every `δ > 0`, `s_n ≤ 2 ^ ((1/16 + δ) n ^ 2)` for all sufficiently large `n`,
where `s_n` is the number of subgroups of `S_n`. Let `K ≤ S_d` and `σ > d / 8`. Then there is an
`ε > 0` such that for all sufficiently large `b`, the subgroups `J ≤ S_b` with
`2 ^ (σ b) ≤ |Z_J(K)|` have at most `2 ^ ((1/16 - ε) b ^ 2)` quotient maps onto `K` in total. -/
theorem exists_eventually_sum_card_orbitQuotientMap_le
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))) : ℝ) ≤ (2 : ℝ) ^ ((1 / 16 + δ) * (n : ℝ) ^ 2))
    (d : ℕ) (K : Subgroup (Perm (Fin d))) {σ : ℝ} (hσ : (d : ℝ) / 8 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      ((∑ J ∈ Finset.univ.filter fun J : Subgroup (Perm (Fin b)) =>
          (2 : ℝ) ^ (σ * b) ≤ Nat.card (OrbitQuotientMap J K),
        Nat.card (OrbitQuotientMap J K) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 / 16 - ε) * (b : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- Over `S_0` every count is at most one, below `2 ^ (σ b)` once `b ≥ 1`.
    have hσ0 : 0 < σ := by simpa using hσ
    refine ⟨1, one_pos, eventually_atTop.mpr ⟨1, fun b hb => ?_⟩⟩
    have hlt : (1 : ℝ) < (2 : ℝ) ^ (σ * b) :=
      Real.one_lt_rpow one_lt_two (mul_pos hσ0 (by exact_mod_cast hb))
    have hempty (J : Subgroup (Perm (Fin b))) :
        ¬(2 : ℝ) ^ (σ * b) ≤ Nat.card (OrbitQuotientMap J K) := fun hle => by
      have hone : (Nat.card (OrbitQuotientMap J K) : ℝ) ≤ 1 := by
        exact_mod_cast card_orbitQuotientMap_le_one (J := J) (L := K)
      linarith
    rw [Finset.filter_false_of_mem fun J _ => hempty J, Finset.sum_empty, Nat.cast_zero]
    positivity
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = σ - d / 8 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; linarith
  have hσe : σ = d / 8 + e := by rw [he]; ring
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 2 * e ^ 2 / ((d : ℝ) + 8 * e) ^ 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ : δ * ((d : ℝ) + 8 * e) ^ 2 = 2 * e ^ 2 := by
    rw [hδdef]
    field_simp
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hs δ hδ0)
  refine ⟨e ^ 2 / (d : ℝ) ^ 2, by positivity, eventually_atTop.mpr ⟨max (max M 1)
    ⌈(σ + 2 * δ * (d + 8 * e) + (d : ℝ) ^ 2 / 16 + δ * (d : ℝ) ^ 2) * (d : ℝ) ^ 2 / e ^ 2⌉₊,
    fun b hb => ?_⟩⟩
  have hbM : M ≤ b := le_of_max_le_left (le_of_max_le_left hb)
  have hb1 : 1 ≤ b := le_of_max_le_right (le_of_max_le_left hb)
  have hbC := Nat.ceil_le.mp (le_of_max_le_right hb)
  have hB1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  -- The moment order `q + 1 = ⌈8 e b / d ^ 2⌉` and the threshold `⌈2 ^ (σ b)⌉`.
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 8 * e * b / (d : ℝ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q + 1 = ⌈x⌉₊ :=
    ⟨⌈x⌉₊ - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne')⟩
  have hqR : (q : ℝ) + 1 = ⌈x⌉₊ := by exact_mod_cast hq
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ∑ J ∈ Finset.univ.filter fun J : Subgroup (Perm (Fin b)) =>
      (2 : ℝ) ^ (σ * b) ≤ Nat.card (OrbitQuotientMap J K), Nat.card (OrbitQuotientMap J K) :=
    ⟨_, rfl⟩
  rw [← hX]
  have hmoment := orbitQuotientMap_tail_le b d q ⌈(2 : ℝ) ^ (σ * b)⌉₊ K
  have hsum : (∑ J : Subgroup (Perm (Fin b)), if ⌈(2 : ℝ) ^ (σ * b)⌉₊ ≤
      Nat.card (OrbitQuotientMap J K) then Nat.card (OrbitQuotientMap J K) else 0) = X := by
    rw [hX, Finset.sum_filter]
    exact Finset.sum_congr rfl fun J _ => if_congr Nat.ceil_le rfl rfl
  rw [hsum] at hmoment
  -- The subgroup count at degree `b + (q + 1) d`.
  have hn := hM (b + (q + 1) * d) (hbM.trans (Nat.le_add_right _ _))
  have hcast : ((b + (q + 1) * d : ℕ) : ℝ) = b + ((q : ℝ) + 1) * d := by push_cast; ring
  rw [hcast] at hn
  have hmomentR : (⌈(2 : ℝ) ^ (σ * b)⌉₊ : ℝ) ^ q * X ≤
      (2 : ℝ) ^ ((1 / 16 + δ) * (b + ((q : ℝ) + 1) * d) ^ 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hmoment
    rw [Nat.cast_mul, Nat.cast_pow] at h
    exact h.trans hn
  have hthreshold : (2 : ℝ) ^ (σ * b * q) ≤ (⌈(2 : ℝ) ^ (σ * b)⌉₊ : ℝ) ^ q := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    gcongr
    exact Nat.le_ceil _
  have hpow : 0 < (2 : ℝ) ^ (σ * b * q) := by positivity
  have hXbound : (X : ℝ) ≤ (2 : ℝ) ^ ((1 / 16 + δ) * (b + ((q : ℝ) + 1) * d) ^ 2 - σ * b * q) := by
    rw [Real.rpow_sub two_pos, le_div_iff₀ hpow]
    calc
      (X : ℝ) * (2 : ℝ) ^ (σ * b * q) ≤ (⌈(2 : ℝ) ^ (σ * b)⌉₊ : ℝ) ^ q * X := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg _)
      _ ≤ _ := hmomentR
  have hexp := moment_exponent_le hD he0 hσe hδ hδ0 hB1 hx (hqR ▸ Nat.le_ceil x)
    (hqR ▸ Nat.ceil_lt_add_one hx0.le) hbC
  exact hXbound.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)

end Erdos1162
