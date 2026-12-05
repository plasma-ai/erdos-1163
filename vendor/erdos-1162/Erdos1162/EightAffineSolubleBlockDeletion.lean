module

public import Erdos1162.EightAffineSolubleBlockComparison
import Erdos1162.ComparedOrbitDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Deletion of soluble affine eight-point blocks

`HasSolubleEightAffineBlockAction` requires a transitive action with a minimal eight-point block
whose induced group has an abelian minimal normal subgroup. In that induced group, a point
stabilizer has a normal subgroup of order seven with quotient order dividing three. Assuming
`|Sub(S_n)| ≤ 2^((1/16 + δ)n²)` eventually for every `δ > 0`, the family ratio for a fixed such
local action, or for all such actions below a fixed width cutoff, is eventually bounded by a
constant times `2^(-n/256)/n` times the sum of unrestricted ratios below `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

open scoped Pointwise

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The strict width comparison counts the original affine eight-point
block when the actual complement has the two specified cyclic layers. -/
theorem eight_affine_soluble_original_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 8)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (V : Subgroup (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B))) [V.Normal]
    (hV : Nat.card V = 7) (hVq : Nat.card ((stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)) ⧸ V) ∣ 3)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨D,hD⟩ := eight_affine_soluble_original_block_comparison U hB hsize N hN hmin V hV hVq
  let s := Nat.card (blockSystem U B)
  let Q := inducedGroup U (blockSystem U B)
  let e : (blockSystem U B) ≃ Fin s := Finite.equivFin (blockSystem U B)
  let f : Q →* Perm (Fin s) := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*((b+1:ℕ):ℝ)^0*(2:ℝ)^(((47/60:ℝ)*s)*b)*Nat.card (OrbitQuotientMap J f.range) := by
    rw [← orbit_quotient_maps_congr J (MonoidHom.ofInjective hf),pow_zero,mul_one]
    exact hD b J
  have hprod : 8*s = w := by simpa only [s,hsize,Nat.card_fin] using hB.card_mul_card_blockSystem
  have hhalf : w/2 = 4*s := by omega
  have hw : 0 < w := by have : 2 ≤ s := hB.two_le_card_blockSystem; omega
  have hmargin : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-(47/60:ℝ)*s-(s:ℝ)/8 := by
    rw [hhalf]
    push_cast
    linarith only [show (2:ℝ) ≤ s by exact_mod_cast hB.two_le_card_blockSystem]
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w s 0 U f.range (D:ℝ)
    ((47/60:ℝ)*s) (by positivity) (by linarith) (Eventually.of_forall hcomp) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence hw U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)

/-- The original block stabilizer has a normal group of order seven and
quotient of order dividing three. -/
def HasSolubleEightAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U x B) (N : Subgroup (inducedGroup (stabilizer U B) B)),
      Nat.card B = 8 ∧ N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
      (∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N) ∧
      ∃ (V : Subgroup (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B))) (_ : V.Normal),
        Nat.card V = 7 ∧ Nat.card ((stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)) ⧸ V) ∣ 3

/-- The marked block action is on an orbit below the actual cutoff. -/
def HasBoundedSolubleEightAffineBlockAction (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasSolubleEightAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_soluble_eight_affine_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasSolubleEightAffineBlockAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨ht,x,B,hB,N,hsize,hN,hne,hcomm,hmin,V,hVN,hV,hVq⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let := hVN
  exact eight_affine_soluble_original_block_forward_row U hB hsize N hne hmin V hV hVq hcoarse

/-- Sum the marked affine eight-point comparisons below the same orbit cutoff. -/
theorem bounded_soluble_eight_affine_block_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSolubleEightAffineBlockAction c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // HasSolubleEightAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => fixed_soluble_eight_affine_block_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedSolubleEightAffineBlockAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162

/-- info: 'Erdos1162.bounded_soluble_eight_affine_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_soluble_eight_affine_block_forward_row
