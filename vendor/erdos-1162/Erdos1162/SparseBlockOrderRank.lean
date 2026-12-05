module

public import Erdos1162.MinimalBlock
public import Erdos1162.PrimeRankExtension
public import Erdos1162.OrbitKernelComparison
import Mathlib.Tactic.Linarith

/-!
# Rank of transitive groups with small block components

For a faithful transitive action of degree `w` with `m` translates of a minimal block `B` and
component order at most `2^k`, `rank_le_top_of_component_order` gives `rk(A) ≤ rk(top) + k m`. Under
a sublinear bound on the logarithm of the component order, `sparse_block_order_rank_increment`
extends the increment bound `ε w` from bounded block sizes to all sizes, for each `ε > 0` and all
large degrees `w`. With component order at most `2^⌊|B|/4096⌋` and top rank at most `w`,
`original_minimal_block_half_degree_order_comparison` compares quotient maps with degree `⌊w/2⌋` at
cost `2^⌊w(b+w)/1024⌋`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped Pointwise

namespace Erdos1162

namespace IsMinimalBlock

variable {A X : Type} [Group A] [Finite A] [Finite X] [MulAction A X]
    [IsPretransitive A X] [FaithfulSMul A X] {x : X}
    {B : Set X} (hB : IsMinimalBlock A x B)

include hB

/-- The kernel of the action on the actual blocks embeds in the product
of the literal local component groups. -/
theorem card_top_kernel_le :
    Nat.card (MulAction.toPermHom A (blockSystem A B)).ker ≤
      Nat.card (inducedGroup (stabilizer A B) B) ^ Nat.card (blockSystem A B) := by
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let code (g : (MulAction.toPermHom A (blockSystem A B)).ker) := (ρ g.val).left
  have hright (g : (MulAction.toPermHom A (blockSystem A B)).ker) : (ρ g.val).right = 1 := by
    apply Subtype.ext
    exact MonoidHom.mem_ker.mp g.property
  have hinj : Function.Injective code := by
    intro g h he
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    exact SemidirectProduct.ext he ((hright g).trans (hright h).symm)
  have hcard := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_fun] at hcard
  exact hcard

/-- An order bound on the local component bounds the cost of lifting
generators from the actual block top. -/
theorem rank_le_top_of_component_order {k : ℕ}
    (h : Nat.card (inducedGroup (stabilizer A B) B) ≤ 2^k) :
    Group.rank A ≤ Group.rank (MulAction.toPermHom A (blockSystem A B)).range +
      k * Nat.card (blockSystem A B) := by
  let f := MulAction.toPermHom A (blockSystem A B)
  have ho : Nat.card f.ker ≤ 2^(k*Nat.card (blockSystem A B)) := by
    rw [pow_mul]
    exact hB.card_top_kernel_le.trans (Nat.pow_le_pow_left h _)
  have hlog := (rank_le_natLog_card f.ker).trans (Nat.log_mono_right ho)
  rw [Nat.log_pow (by decide : 1 < 2)] at hlog
  exact (rank_le_rank_ker_add_rank_range f).trans <| by rw [add_comm]; exact Nat.add_le_add_left hlog _

end IsMinimalBlock

/-- A sublinear order bound on large fibres and a rank bound on bounded
fibres give a uniform sublinear cost for lifting generators from the top. -/
theorem sparse_block_order_rank_increment (q : ℕ → ℕ)
    (hOrder : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, (q r:ℝ) ≤ ε*r)
    (hBounded : ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop,
      ∀ (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w)) (x : Fin w),
        letI := ht
        ∀ B : Set (Fin w), IsMinimalBlock U x B → Nat.card B ≤ R →
          (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range + ε*w)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop,
      ∀ (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w)) (x : Fin w),
        letI := ht
        ∀ B : Set (Fin w), IsMinimalBlock U x B →
          Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(q (Nat.card B)) →
          (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range + ε*w := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hOrder ε hε)
  filter_upwards [hBounded R ε hε] with w hw
  intro U ht x
  let := ht
  intro B hB hD
  by_cases hsmall : Nat.card B ≤ R
  · exact hw U ht x B hB hsmall
  · have hf := hR (Nat.card B) (by omega)
    have hprod : Nat.card B * Nat.card (blockSystem U B) = w := by
      simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
    have hprod' : (Nat.card B:ℝ) * (Nat.card (blockSystem U B):ℝ) = w := by exact_mod_cast hprod
    have hcost : (q (Nat.card B):ℝ) * (Nat.card (blockSystem U B):ℝ) ≤ ε*w := by
      calc
        _ ≤ (ε * (Nat.card B:ℝ)) * (Nat.card (blockSystem U B):ℝ) :=
          mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)
        _ = ε*w := by rw [mul_assoc, hprod']
    have hRank : (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range +
        (q (Nat.card B):ℝ) * (Nat.card (blockSystem U B):ℝ) := by
      exact_mod_cast hB.rank_le_top_of_component_order hD
    exact hRank.trans (add_le_add le_rfl hcost)

private theorem kernel_exponent_le_half_degree_budget {w k r b : ℕ}
    (hk : k*4096 ≤ w) (hr : r ≤ w) : k*(b+2*k+r) ≤ w*(b+w)/1024 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
  calc
    k*(b+2*k+r)*1024 = k*((b+2*k+r)*1024) := by rw [Nat.mul_assoc]
    _ ≤ k*((4*(b+w))*1024) := Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ (by omega))
    _ = (k*4096)*(b+w) := by ring
    _ ≤ w*(b+w) := Nat.mul_le_mul_right _ hk

/-- A sufficiently small component yields a comparison on half the
original labels, uniformly over every exterior permutation subgroup. -/
theorem original_minimal_block_half_degree_order_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hD : Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(Nat.card B/4096))
    (hRank : Group.rank (MulAction.toPermHom U (blockSystem U B)).range ≤ w) :
    ∃ L : Subgroup (Perm (Fin (w/2))), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ 2^(w*(b+w)/1024) * Nat.card (OrbitQuotientMap J L) := by
  classical
  let r := Nat.card B
  let s := Nat.card (blockSystem U B)
  have hprod : r*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hsw : 2*s ≤ w := (Nat.mul_le_mul_right s hB.two_le_card).trans_eq hprod
  have hhalf : s ≤ w/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rwa [Nat.mul_comm])
  let i : blockSystem U B ↪ Fin (w/2) :=
    (Finite.equivFin (blockSystem U B)).toEmbedding.trans (Fin.castLEEmb hhalf)
  let top := MulAction.toPermHom U (blockSystem U B)
  let f := (Perm.viaEmbeddingHom i).comp top.range.subtype
  let π := f.rangeRestrict.comp top.rangeRestrict
  have hf : Function.Injective f :=
    (Perm.viaEmbeddingHom_injective i).comp top.range.subtype_injective
  have hπ : Function.Surjective π :=
    f.rangeRestrict_surjective.comp top.rangeRestrict_surjective
  have hker : π.ker = top.ker := by
    ext g
    change f.rangeRestrict (top.rangeRestrict g) = 1 ↔ top g = 1
    rw [← map_one f.rangeRestrict, (hf.of_comp (f := Subtype.val)).eq_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hk : Nat.card π.ker ≤ 2^(w/4096) := by
    rw [hker]
    refine hB.card_top_kernel_le.trans ((Nat.pow_le_pow_left hD s).trans ?_)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr
    calc
      (r/4096)*s*4096 = ((r/4096)*4096)*s := by ring
      _ ≤ r*s := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = w := hprod
  have hr : Group.rank f.range ≤ w :=
    (Group.rank_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans hRank
  refine ⟨f.range,fun b J => (orbitQuotientMap_le_kernel_order J π hπ hk).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (kernel_exponent_le_half_degree_budget (Nat.div_mul_le_self w 4096) hr))

/-- info: 'Erdos1162.sparse_block_order_rank_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparse_block_order_rank_increment

/-- info: 'Erdos1162.original_minimal_block_half_degree_order_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms original_minimal_block_half_degree_order_comparison

end Erdos1162
