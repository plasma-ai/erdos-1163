module

public import Erdos1162.DerangementCycleCover
public import Erdos1162.MinimalBlock
public import Erdos1162.WeightedCycleWreathComparison

/-!
# Weighted top comparison on original minimal blocks

For a transitive `U ≤ S_w` with a minimal block `B`, `original_block_weighted_top_comparison` finds
a group `L` on the block system `Σ_B` and constants `C`, `k` such that, for every `J ≤ S_b`, the
number of pairs of a normal subgroup `N ⊴ U` and an epimorphism `J → U ⧸ N` is at most
`C(b+1)^k · 2^((|Σ_B|/2)·β·b)` times the same count for `L`. Here `β` is the
`affineWreathOrderBudget` of the local component order, so each of its prime factors costs at most
half the block count.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv MulAction WreathProduct
open scoped Pointwise

/-- Keep the literal action on the original minimal blocks and charge at
most half the block count for each prime factor of the local component. -/
theorem original_block_weighted_top_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) :
    ∃ (L : Subgroup (Perm (Fin (Nat.card (blockSystem U B))))) (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ b (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        C*((b+1:ℕ):ℝ)^k*(2:ℝ)^(((Nat.card (blockSystem U B):ℝ)/2)*affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B))*b)*
        Nat.card (OrbitQuotientMap J L) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let Q := inducedGroup U (blockSystem U B)
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have htop : Function.Surjective (rightHom.comp ρ) := toInducedGroup_surjective
  let : IsPretransitive Q (blockSystem U B) := inferInstance
  have hfull := hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding t
  obtain ⟨q,r,hr,seeds,hseed⟩ := exists_cycle_cover_of_pretransitive (Q := Q) hB.two_le_card_blockSystem
  obtain ⟨g,hg⟩ := htop q
  change (ρ g).right = q at hg
  have hcover (i : (blockSystem U B)) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    rw [hg]
    exact hseed i
  obtain ⟨C,k,hC,hcount⟩ := weighted_wreath_top_comparison_of_cycle_cover ρ hρ htop hfull g seeds hcover
  let label := Finite.equivFin (blockSystem U B)
  let f : Q →* Perm (Fin (Nat.card (blockSystem U B))) := label.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := label.permCongrHom.injective.comp Q.subtype_injective
  refine ⟨f.range,C,k,hC,fun b J => ?_⟩
  have h := hcount b J
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hr' : (r:ℝ) ≤ (Nat.card (blockSystem U B):ℝ)/2 := (le_div_iff₀ (by norm_num)).mpr (by
    exact_mod_cast (show r*2 ≤ Nat.card (blockSystem U B) by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr'
    (affineWreathOrderBudget_nonneg _)) (Nat.cast_nonneg _)

end Erdos1162

/-- info: 'Erdos1162.original_block_weighted_top_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.original_block_weighted_top_comparison
