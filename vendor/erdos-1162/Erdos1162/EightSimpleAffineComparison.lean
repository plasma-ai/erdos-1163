module

public import Erdos1162.BinaryFixedWordNormalF32
public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.ElementaryPrimeDualCapacity
public import Erdos1162.MinimalBlock
public import Erdos1162.SimpleWreathTopComparison
import Erdos1162.StrictWidthQuotientComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison for simple affine eight-point blocks

Let `U` be transitive with a minimal eight-point block, `v` the number of blocks, and `φ` a
surjection from the induced group on the block onto a nonabelian simple group. Suppose the kernel of
the wreath embedding followed by `WreathProduct.map φ` is elementary abelian of exponent dividing
two, and every subrepresentation of its conjugation dual needs at most `t` generators with
`2t ≤ 3v`. The marked-action family ratio is eventually bounded by a constant times `2^(-n/256)/n`
times the sum of unrestricted ratios below `n`
(`eight_simple_affine_block_forward_row_of_dual_capacity`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- Once the binary translation kernel has at most three tests per two
blocks, a nonabelian simple complement can be removed with a polynomial
cost. The comparator is the action on the original block set. -/
theorem eight_simple_affine_block_forward_row_of_dual_capacity {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 8)
    {D : Type} [Group D] [Finite D] [IsSimpleGroup D] (hnc : ¬ IsMulCommutative D)
    (φ : inducedGroup (stabilizer U B) B →* D) (hφ : Function.Surjective φ) (t : ℕ)
    (ht : 2*t ≤ 3*Nat.card (blockSystem U B))
    (hcapacity :
      let g := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
      let ρ := hB.canonicalLabelling.imprimitiveEmbedding g
      let K := ((WreathProduct.map φ).comp ρ).ker
      ∃ hc : IsMulCommutative K, ∃ hp : ∀ g : K, g^2 = 1,
        letI := hc
        letI := zmodModule hp
        SubrepresentationsGeneratedByAtMost (conjRepresentation K 2).dual t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let s := Nat.card (blockSystem U B)
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  have hw : 8*s=w := by simpa only [hsize,Nat.card_fin,s] using hB.card_mul_card_blockSystem
  let Q := inducedGroup U (blockSystem U B)
  let g := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding g
  let F := (WreathProduct.map φ).comp ρ
  let K := F.ker
  let eK : (U ⧸ K) ≃* F.range := QuotientGroup.quotientKerEquivRange F
  obtain ⟨hc,hpow,hgen⟩ := hcapacity
  let : IsMulCommutative K := hc
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨A,hfirst⟩ := elementary_prime_quotient_maps_le_of_normal_dual_capacity K 2 hpow t hgen
  have hfull : WreathProduct.SurjectiveOnBlockStabilizers F.range.subtype :=
    ((hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding g).map_comp hφ).range_subtype
  have htop : Function.Surjective (rightHom.comp F.range.subtype) := by
    intro q
    obtain ⟨a,ha⟩ := (show Function.Surjective (rightHom.comp ρ) from toInducedGroup_surjective) q
    exact ⟨F.rangeRestrict a,ha⟩
  obtain ⟨C,k,hsecond⟩ := simple_wreath_top_quotient_maps_le F.range.subtype
    Subtype.val_injective hfull htop hnc
  let e : (blockSystem U B) ≃ Fin s := Finite.equivFin (blockSystem U B)
  let f : Q →* Perm (Fin s) := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let L := f.range
  let eQ : Q ≃* L := MonoidHom.ofInjective hf
  let D₀ : ℝ := (A:ℝ)*C
  have hsR : (2:ℝ) ≤ s := by exact_mod_cast hs
  have htR : (2:ℝ)*t ≤ (3:ℝ)*s := by exact_mod_cast ht
  have hw2 : w/2=4*s := by omega
  have hgap : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4 - (3/4:ℝ)*s - (s:ℝ)/8 := by
    rw [hw2]
    push_cast
    linarith
  have hweight : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D₀*((b+1:ℕ):ℝ)^k*(2:ℝ)^(((3/4:ℝ)*s)*b)*Nat.card (OrbitQuotientMap J L) := by
    apply Filter.Eventually.of_forall
    intro b J
    have h₁ := hfirst b J
    rw [orbit_quotient_maps_congr J eK] at h₁
    have h₂ := hsecond b J
    change Nat.card (OrbitQuotientMap J F.range) ≤ C*(b+1)^k*Nat.card (OrbitQuotientMap J Q) at h₂
    rw [orbit_quotient_maps_congr J eQ] at h₂
    have h₁' : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (A:ℝ)*(2:ℝ)^((b/2:ℕ)*t)*Nat.card (OrbitQuotientMap J F.range) := by exact_mod_cast h₁
    have h₂' : (Nat.card (OrbitQuotientMap J F.range):ℝ) ≤
        (C:ℝ)*((b+1:ℕ):ℝ)^k*Nat.card (OrbitQuotientMap J L) := by exact_mod_cast h₂
    have hbin : (2:ℝ)^((b/2:ℕ)*t) ≤ (2:ℝ)^((3/4:ℝ)*s*b) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hb2 : ((b/2:ℕ):ℝ)*2 ≤ b := by exact_mod_cast Nat.div_mul_le_self b 2
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hb2 (Nat.cast_nonneg (α := ℝ) t),
        mul_le_mul_of_nonneg_right htR (Nat.cast_nonneg (α := ℝ) b)]
    calc
      _ ≤ (A:ℝ)*(2:ℝ)^((3/4:ℝ)*s*b)*Nat.card (OrbitQuotientMap J F.range) :=
        h₁'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbin (by positivity)) (by positivity))
      _ ≤ (A:ℝ)*(2:ℝ)^((3/4:ℝ)*s*b)*((C:ℝ)*((b+1:ℕ):ℝ)^k*Nat.card (OrbitQuotientMap J L)) :=
        mul_le_mul_of_nonneg_left h₂' (by positivity)
      _ = _ := by dsimp [D₀]; ring
  obtain ⟨C₀,hC₀,hrow⟩ := strict_width_quotient_comparison_recurrence w s k U L D₀ ((3/4:ℝ)*s)
    (by positivity) (by linarith) hweight ordinary_coarse_count
  refine ⟨C₀,hC₀,forward_row_of_strict_quotient_recurrence (by omega) U hC₀ ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hC₀
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hrate : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-(3/4:ℝ)*s-(s:ℝ)/8)/6 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) b)]

end Erdos1162

/-- info: 'Erdos1162.eight_simple_affine_block_forward_row_of_dual_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.eight_simple_affine_block_forward_row_of_dual_capacity
