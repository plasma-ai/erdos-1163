module

public import Erdos1162.BinaryAffineOrder
public import Erdos1162.DerangementCycleCover
public import Erdos1162.ElementaryBinaryColdHotComparison
public import Erdos1162.MinimalBlock
public import Erdos1162.VectorWreathCycleCapacity
import Erdos1162.WreathProductAction
import Mathlib.Tactic.NormNum

/-!
# Forward rows for sixteen-point affine minimal blocks

`HasSixteenAffineBlockAction` describes a transitive action with a minimal block of size sixteen
whose local component has an abelian minimal normal subgroup. Assume `GL(4,2)` embeds in `S_8` and,
for every `δ > 0`, the subgroup count of `S_n` is eventually at most `2^((1/16+δ)n²)`. For each
width cutoff, `bounded_sixteen_affine_block_forward_row_of_eight_action` eventually bounds the
family ratio for inducing such an action below the cutoff by `K 2^(-n/256)/n` times the sum of
all-subgroup family ratios in smaller degrees.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

/-- An actual original minimal block of degree sixteen with a commutative
minimal normal subgroup in its primitive local component. -/
def HasSixteenAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w), letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 16 ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
        ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- A marked orbit below the cutoff has an affine minimal block of size sixteen. -/
def HasBoundedSixteenAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasSixteenAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

set_option maxHeartbeats 600000 in
/-- The sixteen-point affine fibre has an eight-point stabilizer action.
The binary translation tests use at most four coordinates per cycle of a
fixed-point-free permutation of the original blocks. -/
theorem sixteen_affine_block_local_forward_row_of_eight_action {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasSixteenAffineBlockAction U)
    (hAction : ∃ f : ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) →* Perm (Fin 8),
      Function.Injective f)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  obtain ⟨ht,x,B,hB,hsize,N,hN,hne,hcomm,hmin⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := Nat.card (blockSystem U B)
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  have hw : 16*s=w := by simpa only [Nat.card_fin,hsize,s] using hB.card_mul_card_blockSystem
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let Q := inducedGroup U (blockSystem U B)
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have htop : Function.Surjective (rightHom.comp ρ) := toInducedGroup_surjective
  let : IsPretransitive Q (blockSystem U B) := inferInstance
  obtain ⟨q,r,hr,seeds,hseed⟩ := exists_cycle_cover_of_pretransitive (Q := Q) hs
  obtain ⟨g,hg⟩ := htop q
  change (ρ g).right = q at hg
  have hcover (i : (blockSystem U B)) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    rw [hg]
    exact hseed i
  let x₀ : B := ⟨x,hB.mem⟩
  have hP := hB.isPreprimitive_inducedGroup
  obtain ⟨hpow,hdim⟩ := primitive_binary_affine_translation_dimension hP x₀ N hne hmin (d := 4) hsize
  obtain ⟨j,hj⟩ := primitive_affine_stabilizer_linear_chart hP x₀ N hne hpow hdim
  obtain ⟨g₀,hg₀⟩ := hAction
  let f₀ := g₀.comp j
  have hf₀ : Function.Injective f₀ := hg₀.comp hj
  let φ := primitive_affine_complement_projection hP x₀ N hne
  have hφ : φ.ker = N := primitive_affine_complement_projection_ker hP x₀ N hne
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hLocal : ∀ x : φ.ker, x^2 = 1 := by rw [hφ]; exact hpow
  let K := ((WreathProduct.map φ).comp ρ).ker
  obtain ⟨hKcomm,hKpow⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let : IsMulCommutative K := hKcomm
  let := zmodModule hLocal
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hcard : Nat.card (Additive φ.ker) = 16 := by
    rw [Nat.card_congr Additive.toMul,hφ]
    exact (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x₀ N hne)).trans hsize
  have hdim' : Module.finrank (ZMod 2) (Additive φ.ker) = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,show (16:ℕ) = 2^4 by decide] at hcard
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard.ge)
  have hgen := elementary_compression_dual_uniform_of_cycle_cover ρ hρ φ hLocal hKpow g seeds hcover
  rw [hdim'] at hgen
  let ρ' := QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)
  let e := WreathProduct.map (Q := Q) (I := blockSystem U B) f₀
  have he : Function.Injective e := WreathProduct.map_injective hf₀
  let label : blockSystem U B ≃ Fin s := Finite.equivFin (blockSystem U B)
  let f := (WreathProduct.toPermOfNumbering (Perm (Fin 8)) Q 8 label).comp (e.comp ρ')
  have hf : Function.Injective f :=
    (WreathProduct.toPermOfNumbering_injective (B := Perm (Fin 8)) (Q := Q) (by decide) label).comp
      (he.comp (QuotientGroup.kerLift_injective _))
  have hv : 8*s < w := by omega
  have hgap : (51/200:ℝ)*(r*4:ℕ)+1/32+1/8 ≤ (((w-8*s)/2:ℕ):ℝ)/4 := by
    have heq : (w-8*s)/2 = 4*s := by omega
    rw [heq]
    have hr' : r*4 ≤ 2*s := by omega
    have hrR : ((r*4:ℕ):ℝ) ≤ ((2*s:ℕ):ℝ) := by exact_mod_cast hr'
    have hsR : (2:ℝ) ≤ s := by exact_mod_cast hs
    push_cast at hrR ⊢
    linarith
  exact elementary_binary_short_comparator_forward_row U K hKpow (r*4) hgen f hf hv hgap hcoarse

/-- The original sixteen-point affine minimal block rows sum over the
finite menu of literal marked actions below any fixed cutoff. -/
theorem bounded_sixteen_affine_block_forward_row_of_eight_action (W : ℕ)
    (hAction : ∃ f : ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) →* Perm (Fin 8),
      Function.Injective f)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSixteenAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasSixteenAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T =>
    sixteen_affine_block_local_forward_row_of_eight_action t.2.val t.2.property hAction hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedSixteenAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun H J he =>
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

/-- info: 'Erdos1162.bounded_sixteen_affine_block_forward_row_of_eight_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_sixteen_affine_block_forward_row_of_eight_action
