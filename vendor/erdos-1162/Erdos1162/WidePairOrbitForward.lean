module

public import Erdos1162.MarkedExteriorColdComparison
public import Erdos1162.MarkedExteriorHotTail
public import Erdos1162.WidePairQuotientMaps
import Mathlib.Tactic

/-!
# Forward row for wide orbits with pair blocks

`WidePairLocalAction U` says that `U` is transitive on `w ≥ 10` points with a minimal block of two
points. Assume that for every `δ > 0` the number of subgroups of `S_n` is eventually at most
`2^((1/16 + δ) n²)`. Then `wide_pair_local_forward_row` gives, for all large `n`, the forward row
with rate `2^(-n/256) / n` for each such `U`, and `bounded_wide_pair_orbit_forward_row` gives one
such row for all these orbits of width below a cutoff `W`. The proof uses the coarse bound only on
exteriors with many binary characters.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- A transitive local action on at least ten labels has an original
minimal block of two labels. -/
def WidePairLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  10 ≤ w ∧ ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 2

/-- The forward row for an actual wide pair action uses the coarse count
only on exteriors of high binary character rank. -/
theorem wide_pair_local_forward_row {w : ℕ} (U : Subgroup (Perm (Fin w))) (hU : WidePairLocalAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨hw,ht,x,B,hB,hf⟩ := hU
  let := ht
  let s := Nat.card (blockSystem U B)
  have hw' : w = 2*s := by simpa only [s,hf,Nat.card_fin] using hB.card_mul_card_blockSystem.symm
  have hs : 5 ≤ s := by omega
  obtain ⟨V,D,t,hm,hcomp⟩ := original_pair_quotient_maps_le_cold hs U hB hf (rfl : Nat.card (blockSystem U B) = s)
  let Hot (b : ℕ) (J : Subgroup (Perm (Fin b))) := BinaryCharacterHotExterior (Nat.card U) J
  have hmargin : (51/200:ℝ)*t+1/16 ≤ ((((w-s)/2:ℕ):ℝ)/4) := by
    rw [show w-s=s by omega]
    linarith only [hm]
  have hcold := local_action_cold_ratio_eventually (show s ≤ w by omega) U V
    (fun b J => ¬ Hot b J) (D:ℝ) ((51/200:ℝ)*t)
    (by positivity) (by positivity) hmargin hcomp
  exact local_action_forward_row_of_cold_hot (show s < w by omega) U Hot
    (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse) hcold

/-- A marked orbit below the cutoff whose original minimal blocks include
one of size two. -/
def HasBoundedWidePairOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : Fin W, ∃ U : Subgroup (Perm (Fin w.val)), WidePairLocalAction U ∧ ∃ u, InducesLocalAction H u U

/-- An original marked block of size two belongs to the bounded wide-pair family. -/
theorem has_bounded_wide_pair_orbit_of_induced {n w W : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))}
    [ht : IsPretransitive U (Fin w)] (x : Fin w) {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hf : Nat.card B = 2) (hw : 10 ≤ w) (hW : w < W)
    (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U) : HasBoundedWidePairOrbit W H :=
  ⟨⟨w,hW⟩,U,⟨hw,ht,x,B,hB,hf⟩,u,hu⟩

/-- All wide original pair systems below a fixed support cutoff obey one
polynomial forward row in both ambient parities. -/
theorem bounded_wide_pair_orbit_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedWidePairOrbit W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // WidePairLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let Row (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hlocal (t : T) := wide_pair_local_forward_row t.2.val t.2.property hcoarse
  choose K hK hrow using hlocal
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n h
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedWidePairOrbit W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // Row t n H}
  have hm (H : Src) : ∃ t : T, Row t n H.val := by
    obtain ⟨w,U,hU,u,hu⟩ := H.property
    exact ⟨⟨w,U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t, Rows t := ⟨(hm H).choose,H.val,(hm H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Σ t, Rows t => z.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at h
  apply (Finset.sum_le_sum (fun t _ => h t)).trans_eq
  simp only [mul_div_assoc,← Finset.sum_mul]
  rfl

end Erdos1162

/-- info: 'Erdos1162.wide_pair_local_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.wide_pair_local_forward_row

/-- info: 'Erdos1162.bounded_wide_pair_orbit_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_wide_pair_orbit_forward_row
