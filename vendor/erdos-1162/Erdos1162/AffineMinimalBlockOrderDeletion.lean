module

public import Erdos1162.PrimitiveElementaryOrderBound
public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.MinimalBlock
public import Erdos1162.OriginalBlockWeightedTopComparison
import Erdos1162.OrbitKernelComparison
import Erdos1162.ComparedOrbitDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward rows for large even affine minimal blocks

Assume that for every `δ > 0`, the subgroup count of `S_n` is eventually at most `2^((1/16+δ)n²)`.
For transitive `U` with a minimal block `B` whose local component has order at most `2^q` and
`8q+2 ≤ |B|`, `original_minimal_block_order_forward_row` eventually bounds the family ratio for
inducing `U` by `K 2^(-n/256)/n` times the sum of all-subgroup family ratios in smaller degrees. The
bound also holds for even affine minimal blocks of size at least 128, uniformly over marked actions
below any fixed width cutoff.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

open scoped Pointwise

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The original block kernel embeds into the product of the actual local
components. The block action therefore pays for the quotient term. -/
theorem original_minimal_block_order_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) {q : ℕ}
    (hC : Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^q) (hgap : 8*q+2 ≤ Nat.card B)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let v := Nat.card (blockSystem U B)
  let k := v*q
  let Q := inducedGroup U (blockSystem U B)
  let π : U →* Q := toInducedGroup U (blockSystem U B)
  have hπ : Function.Surjective π := toInducedGroup_surjective
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let a (g : π.ker) : (blockSystem U B) → (inducedGroup (stabilizer U B) B) := (ρ g.val).left
  have ha : Function.Injective a := by
    intro g h he
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext he
    exact (show (ρ g.val).right = 1 from g.property).trans
      (show (ρ h.val).right = 1 from h.property).symm
  have hK : Nat.card π.ker ≤ 2^k := by
    apply (Nat.card_le_card_of_injective a ha).trans
    rw [Nat.card_fun]
    change Nat.card (inducedGroup (stabilizer U B) B) ^ v ≤ 2^(v*q)
    rw [Nat.mul_comm v q,pow_mul]
    exact Nat.pow_le_pow_left hC v
  let e : (blockSystem U B) ≃ Fin v := Finite.equivFin (blockSystem U B)
  let f : Q →* Perm (Fin v) := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let C := f.range
  let D : ℝ := 2^(k*(2*k+Group.rank Q):ℕ)
  have hv : 2 ≤ v := hB.two_le_card_blockSystem
  have hprod : Nat.card B*v = w := by simpa only [v,Nat.card_fin] using hB.card_mul_card_blockSystem
  have hwlow : (8*q+2)*v ≤ w := hprod ▸ Nat.mul_le_mul_right v hgap
  have hw : 0 < w := by
    have hh := Nat.mul_le_mul (show 2 ≤ 8*q+2 by omega) hv
    exact (by decide : 0 < 2*2).trans_le (hh.trans hwlow)
  have hwlowR : ((8:ℝ)*q+2)*v ≤ w := by exact_mod_cast hwlow
  have hwR : (w:ℝ) ≤ 2*((w/2:ℕ):ℝ)+1 := by exact_mod_cast (show w ≤ 2*(w/2)+1 by omega)
  have hvR : (2:ℝ) ≤ v := by exact_mod_cast hv
  have hmargin : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-(k:ℝ)-(v:ℝ)/8 := by
    dsimp only [k]
    push_cast
    nlinarith only [hwlowR,hwR,hvR]
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*((b+1:ℕ):ℝ)^0*(2:ℝ)^((k:ℝ)*b)*Nat.card (OrbitQuotientMap J C) := by
    have h := orbitQuotientMap_le_kernel_order J π hπ hK
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf),
      show k*(b+2*k+Group.rank Q) = k*(2*k+Group.rank Q)+k*b by ring,pow_add] at h
    simpa only [D,pow_zero,mul_one,← Nat.cast_mul,Real.rpow_natCast] using
      (show (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (2:ℝ)^(k*(2*k+Group.rank Q))*(2:ℝ)^(k*b:ℕ)*Nat.card (OrbitQuotientMap J C) by
        exact_mod_cast h)
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v 0 U C D (k:ℝ)
    (by positivity) (by linarith) (Eventually.of_forall hweight) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence hw U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)

private theorem higher_even_affine_order_margin (d : ℕ) (hd : 7 ≤ d) :
    20*(d*(d+1))+18 ≤ 9*2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hm : 2*d ≤ d*d := Nat.mul_le_mul_right d (by omega)
    calc
      20*((d+1)*(d+1+1))+18 ≤ 2*(20*(d*(d+1))+18) := by nlinarith only [hd,hm]
      _ ≤ 2*(9*2^d) := Nat.mul_le_mul_left 2 ih
      _ = 9*2^(d+1) := by rw [pow_succ]; ring

/-- The weighted comparison on original block labels gives a forward row for
every even affine fibre of size at least 128. -/
theorem large_even_affine_original_minimal_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hsize : 128 ≤ Nat.card B) (heven : Even (Nat.card B))
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  obtain ⟨d,hd,hC⟩ := card_le_of_preprimitive_elementary_normal hB.isPreprimitive_inducedGroup
    (⟨x,hB.mem⟩ : B) N hN hp hpow
  have hp2 : 2 = p := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp
    (hd ▸ (even_iff_two_dvd.mp heven))
  subst p
  have hdim : 7 ≤ d := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ 6 by omega)
    rw [hd] at hsize
    norm_num at hpow
    omega
  let v := Nat.card (blockSystem U B)
  let q := d*(d+1)
  let η := (v:ℝ)/2*affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B))
  obtain ⟨L,C,k,hCnonneg,hweight⟩ := original_block_weighted_top_comparison U hB
  have hbudget : affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B)) ≤ (5/9:ℝ)*q :=
    affineWreathOrderBudget_le_of_le_two_pow Nat.card_pos.ne' hC
  have hη : η ≤ (v:ℝ)/2*((5/9:ℝ)*q) := mul_le_mul_of_nonneg_left hbudget (by positivity)
  have hv : (2:ℝ) ≤ v := by exact_mod_cast hB.two_le_card_blockSystem
  have hnum : (20:ℝ)*q+18 ≤ 9*(2:ℝ)^d := by
    exact_mod_cast higher_even_affine_order_margin d hdim
  have hprod : Nat.card B*v = w := by simpa only [v,Nat.card_fin] using hB.card_mul_card_blockSystem
  have hwe : Even w := hprod ▸ heven.mul_right v
  have hwHalf : 2*(w/2) = w := by obtain ⟨a,ha⟩ := hwe; omega
  have hw : (2:ℝ)*((w/2:ℕ):ℝ) = (2:ℝ)^d*v := by
    exact_mod_cast (hwHalf.trans (hprod.symm.trans (congrArg (fun r => r*v) hd)))
  have hscaled := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg (α := ℝ) v)
  have hmargin : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8 := by
    nlinarith only [hscaled,hη,hv,hw]
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v k U L C η hCnonneg
    (by linarith) (Eventually.of_forall hweight) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (Nat.zero_lt_of_lt x.isLt) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)

/-- A local action has an original even affine block of size at least 128. -/
def HasLargeEvenAffineMinimalBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ (B : Set (Fin w)) (_hB : IsMinimalBlock U x B) (N : Subgroup (inducedGroup (stabilizer U B) B)),
      128 ≤ Nat.card B ∧ Even (Nat.card B) ∧ N.Normal ∧ N ≠ ⊥ ∧
      IsMulCommutative N ∧ (∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N)

/-- The marked action occurs below the fixed orbit cutoff. -/
def HasBoundedLargeEvenAffineMinimalBlockAction (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasLargeEvenAffineMinimalBlockAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_large_even_affine_minimal_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasLargeEvenAffineMinimalBlockAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨h,x,B,hB,N,hsize,heven,hN,hne,hcomm,hmin⟩ := hU
  let := h
  let := hN
  let := hcomm
  exact large_even_affine_original_minimal_block_forward_row U hB hsize heven N hne hmin hcoarse

/-- The weighted order budget counts every marked action of bounded width
with a large even affine original minimal block. -/
theorem bounded_large_even_affine_minimal_block_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedLargeEvenAffineMinimalBlockAction c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // HasLargeEvenAffineMinimalBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => fixed_large_even_affine_minimal_block_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedLargeEvenAffineMinimalBlockAction c H}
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

/-- info: 'Erdos1162.original_minimal_block_order_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.original_minimal_block_order_forward_row

/-- info: 'Erdos1162.large_even_affine_original_minimal_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_even_affine_original_minimal_block_forward_row

/-- info: 'Erdos1162.bounded_large_even_affine_minimal_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_large_even_affine_minimal_block_forward_row
