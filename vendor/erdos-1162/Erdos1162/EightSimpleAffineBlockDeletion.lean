module

public import Erdos1162.DerangementCycleCover
public import Erdos1162.EightSimpleAffineComparison
public import Erdos1162.PrimitiveAffineComplement
public import Erdos1162.VectorWreathCycleCapacity
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.NormNum

/-!
# Deletion of simple affine eight-point blocks

`HasEightSimpleAffineBlockAction U` says that `U` is transitive with a minimal affine block of size
eight whose point stabilizer is nonabelian simple. For each such `U`, the subgroups with a marked
orbit with local action `U` have family ratio eventually at most a constant times `2^(-n/256)/n`
times the sum of the total ratios in smaller degrees
(`eight_simple_affine_block_local_forward_row`), and the same holds for all such actions below a
width cutoff together (`bounded_eight_simple_affine_block_forward_row`). The proof uses a
derangement of the blocks, which needs at most three binary translation seeds per two blocks.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- An original minimal affine block has degree eight and its actual point
stabilizer is nonabelian simple. -/
def HasEightSimpleAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w), letI := ht
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U x B) (N : Subgroup (inducedGroup (stabilizer U B) B)),
      Nat.card B = 8 ∧ N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
      (∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N) ∧
      IsSimpleGroup (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)) ∧
      ¬ IsMulCommutative (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B))

/-- The marked orbit occurs below the fixed orbit cutoff. -/
def HasBoundedEightSimpleAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasEightSimpleAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

/-- A derangement of the actual block set supplies at most three binary
translation seeds per two blocks. The simple complement is then removed. -/
theorem eight_simple_affine_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasEightSimpleAffineBlockAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  obtain ⟨ht,x,B,hB,N,hsize,hN,hne,hcomm,hmin,hsimple,hnc⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let := hsimple
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let Q := inducedGroup U (blockSystem U B)
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have htop : Function.Surjective (rightHom.comp ρ) := toInducedGroup_surjective
  let : IsPretransitive Q (blockSystem U B) := inferInstance
  obtain ⟨q,r,hr,seeds,hseed⟩ := exists_cycle_cover_of_pretransitive (Q := Q) hB.two_le_card_blockSystem
  obtain ⟨g,hg⟩ := htop q
  change (ρ g).right = q at hg
  have hcover (i : (blockSystem U B)) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    rw [hg]
    exact hseed i
  let z : B := ⟨x,hB.mem⟩
  have hP := hB.isPreprimitive_inducedGroup
  have hcardN : Nat.card N = 8 := (Nat.card_congr
    (primitive_commutative_normal_eval_equiv hP z N hne)).trans hsize
  obtain ⟨p,hp,hdvd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  rw [hcardN,show (8:ℕ) = 2^3 by decide] at hdvd
  have h2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  subst p
  let φ := primitive_affine_complement_projection hP z N hne
  have hφ : φ.ker = N := primitive_affine_complement_projection_ker hP z N hne
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hLocal : ∀ x : φ.ker, x^2 = 1 := by rw [hφ]; exact hpow
  let K := ((WreathProduct.map φ).comp ρ).ker
  obtain ⟨hKcomm,hKpow⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let : IsMulCommutative K := hKcomm
  let := zmodModule hLocal
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hcard : Nat.card (Additive φ.ker) = 8 := by
    rw [Nat.card_congr Additive.toMul,hφ,hcardN]
  have hdim : Module.finrank (ZMod 2) (Additive φ.ker) = 3 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,show (8:ℕ) = 2^3 by decide] at hcard
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard.ge)
  have hgen := elementary_compression_dual_uniform_of_cycle_cover ρ hρ φ hLocal hKpow g seeds hcover
  rw [hdim] at hgen
  have ht' : 2*(r*3) ≤ 3*Nat.card (blockSystem U B) := by omega
  exact eight_simple_affine_block_forward_row_of_dual_capacity U hB hsize hnc φ
    (primitive_affine_complement_projection_surjective hP z N hne) (r*3) ht' ⟨hKcomm,hKpow,hgen⟩

/-- The comparison sums over the finite menu of literal marked actions
below an arbitrary fixed orbit cutoff. -/
theorem bounded_eight_simple_affine_block_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedEightSimpleAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasEightSimpleAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => eight_simple_affine_block_local_forward_row t.2.val t.2.property
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedEightSimpleAffineBlockAction W H}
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

/-- info: 'Erdos1162.bounded_eight_simple_affine_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_eight_simple_affine_block_forward_row
