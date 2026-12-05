module

public import Erdos1162.AffineThirtyTwoCharacterBudget
public import Erdos1162.BinaryAffineOrder
public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.DerangementCycleCover
public import Erdos1162.MinimalBlock
public import Erdos1162.SymbolicCycleWreathComparison
import Erdos1162.ComparedOrbitDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward rows for thirty-two-point affine minimal blocks

For transitive `U` with a minimal block of size 32 and an abelian minimal normal subgroup in its
local component, `affine_thirty_two_original_block_comparison` chooses `L` on the `s` blocks. For
every `J ≤ S_b`, the number of epimorphisms onto quotients of `U`, summed over normal denominators,
is at most `D (b+1)^k 2^((245/64)s b)` times the analogous count for `L`. Assuming the eventual
coarse subgroup bound at every positive quadratic tolerance, the marked family satisfies an
exponential forward bound, also uniformly below each fixed width cutoff.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- An actual affine fibre of size thirty-two admits a comparison on the
original block set with the joint prime-character exponent. -/
theorem affine_thirty_two_original_block_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 32)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ (L : Subgroup (Perm (Fin (Nat.card (blockSystem U B))))) (D : ℝ) (k : ℕ), 0 ≤ D ∧
      ∀ b (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤ D*((b+1:ℕ):ℝ)^k*
          (2:ℝ)^((245/64:ℝ)*Nat.card (blockSystem U B)*b)*Nat.card (OrbitQuotientMap J L) := by
  classical
  let I := blockSystem U B
  let s := Nat.card I
  let Q := inducedGroup U I
  let : Fintype I := Fintype.ofFinite _
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have hTop : Function.Surjective (rightHom.comp ρ) := by
    change Function.Surjective (WreathProduct.blockProjection.comp ρ)
    rw [hB.canonicalLabelling.blockProjection_comp_imprimitiveEmbedding]
    exact toInducedGroup_surjective
  let : IsPretransitive Q I := inferInstance
  obtain ⟨q,r,hr,seeds,hseeds⟩ :=
    exists_cycle_cover_of_pretransitive (Q := Q) (I := I) hB.two_le_card_blockSystem
  obtain ⟨g,hg⟩ := hTop q
  change (ρ g).right = q at hg
  have hcover (i : I) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    rw [hg]
    exact hseeds i
  have hfull := hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding t
  obtain ⟨C,k,hcount⟩ := symbolic_wreath_top_comparison_of_cycle_cover ρ hρ hTop hfull g seeds hcover
  have hdiv : Nat.card (inducedGroup (stabilizer U B) B) ∣ affineThirtyTwoOrder :=
    primitive_affine_thirty_two_card_dvd hB.isPreprimitive_inducedGroup
      (⟨x,hB.mem⟩ : B) N hne hmin hsize
  let e : I ≃ Fin s := Finite.equivFin I
  let f : Q →* Perm (Fin s) := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let L := f.range
  let D : ℝ := (C:ℝ)*((312480:ℝ)^Nat.card U)^r
  refine ⟨L,D,k,by positivity,fun b J => ?_⟩
  obtain ⟨M,hM,hchar,hcost⟩ := exists_affineThirtyTwo_character_budget J (Nat.card U) Nat.card_pos
  have h := hcount b J M hM (fun p F _ hF hi => hchar p F hF hi)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (C:ℝ)*((b+1:ℕ):ℝ)^k*
        (((Nat.card (inducedGroup (stabilizer U B) B)).primeFactorsList.map (fun p => M p ^ r)).prod:ℝ)*
          Nat.card (OrbitQuotientMap J L) := by exact_mod_cast h
  have hr' : (2:ℝ)*r ≤ s := by
    have hh : 2*r ≤ s := by change r ≤ s/2 at hr; omega
    exact_mod_cast hh
  have hb := Nat.cast_nonneg (α := ℝ) b
  have he : (2:ℝ)^((245/32:ℝ)*r*b) ≤ (2:ℝ)^((245/64:ℝ)*s*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hr' hb]
  calc
    _ ≤ (C:ℝ)*((b+1:ℕ):ℝ)^k*
          (((312480:ℝ)^Nat.card U)^r*(2:ℝ)^((245/64:ℝ)*s*b))*
            Nat.card (OrbitQuotientMap J L) := by
      apply hreal.trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hcost r (Nat.card (inducedGroup (stabilizer U B) B)) hdiv).trans (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by dsimp only [D,s]; ring

/-- Marking the actual degree-thirty-two affine fibre yields the same
exponential forward row in both ambient parities. -/
theorem affine_thirty_two_original_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 32)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨L,D,k,hD,hcount⟩ := affine_thirty_two_original_block_comparison U hB hsize N hne hmin
  let s := Nat.card (blockSystem U B)
  let η : ℝ := (245/64:ℝ)*s
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  have hws : 32*s = w := by simpa only [s,hsize,Nat.card_fin] using hB.card_mul_card_blockSystem
  have hw : w/2 = 16*s := by omega
  have hgap : (3/32:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(s:ℝ)/8 := by
    rw [hw]
    dsimp only [η]
    push_cast
    linarith only [show (2:ℝ) ≤ s by exact_mod_cast hs]
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w s k U L D η hD
    (by linarith) (.of_forall hcount) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (Nat.zero_lt_of_lt x.isLt) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hrate : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-η-(s:ℝ)/8)/6 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) b)]

/-- The local action has an original minimal affine fibre of size thirty-two. -/
def HasAffineThirtyTwoOriginalBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 32 ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥ ∧
        (∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N)

/-- An actual marked action has the specified affine fibre below the cutoff. -/
def HasBoundedAffineThirtyTwoOriginalBlockAction (W : ℕ) {n : ℕ}
    (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasAffineThirtyTwoOriginalBlockAction U ∧ ∃ u, InducesLocalAction H u U

/-- The fixed cutoff sums the forward rows of the finitely many actual affine marks. -/
theorem bounded_affine_thirty_two_original_block_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedAffineThirtyTwoOriginalBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasAffineThirtyTwoOriginalBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
    obtain ⟨ht,x,B,hB,hsize,N,hN,hComm,hne,hmin⟩ := t.2.property
    let := ht
    let := hN
    let := hComm
    exact affine_thirty_two_original_block_forward_row t.2.val hB hsize N hne hmin hcoarse
  choose K hK hrows using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrows] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedAffineThirtyTwoOriginalBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hmark (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun t : Σ t : T, Rows t => t.2.val) h)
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

/-- info: 'Erdos1162.bounded_affine_thirty_two_original_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_affine_thirty_two_original_block_forward_row

end Erdos1162
