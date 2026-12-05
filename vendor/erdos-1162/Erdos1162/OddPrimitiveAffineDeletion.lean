module

public import Erdos1162.BinaryFixedWordNormalF32
public import Erdos1162.ChiefSection
public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.NaturalFourQuotientCount
public import Erdos1162.PrimitiveAffineOddSource
public import Erdos1162.SmallBinaryKernelComparator
import Mathlib.Tactic

/-!
# Forward rows for odd primitive affine actions

For a primitive `U ≤ S_w` with `w` odd, `w ≥ 13` and a nontrivial commutative minimal normal
subgroup, `odd_primitive_affine_local_forward_row` shows that subgroups inducing `U` have family
ratio eventually at most `K·2^(-n/256)/n` times the sum of all ratios in smaller degrees. Defines
`HasBoundedOddPrimitiveAffineAction W` for such actions of degree below `W`, and
`bounded_odd_primitive_affine_forward_row` gives one row for the whole family in both parities.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The inverse-pair quotient and one binary factor account for the proper
quotients. The common exterior character bound accounts for the full target. -/
theorem odd_primitive_affine_local_forward_row {w : ℕ} (hOdd : Odd w) (hWidth : 13 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hPrim : IsPreprimitive U (Fin w))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hMin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  let x : Fin w := ⟨0,by omega⟩
  let q := QuotientGroup.mk' N
  let v := (w-1)/2+2
  obtain ⟨P,π,hπ,hπK⟩ := primitive_odd_affine_inverse_pair_cover hOdd U hPrim x N hN
  obtain ⟨L,D,hComp⟩ := exists_binary_kernel_orbit_quotient_comparator P π hπ hπK
  have hProper (M : Subgroup U) (hM : M.Normal) (hne : M ≠ ⊥) : q.ker ≤ M := by
    let : M.Normal := hM
    rw [QuotientGroup.ker_mk']
    exact primitive_commutative_minimal_normal_le_nontrivial_normal hPrim x N hN hMin M hne
  let A := Nat.card (U ≃* U)
  have hWeight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*Nat.card (OrbitQuotientMap J L)+(A:ℝ)*(2:ℝ)^b := by
    have h := (card_orbitQuotientMap_le_of_ker_le J q
      (QuotientGroup.mk'_surjective N) hProper).trans
      (Nat.add_le_add (hComp b J) (primitive_affine_epimorphisms_le_two_pow U hPrim x N hN hMin J))
    exact_mod_cast h
  have hHalf : (w-1)/2 = w/2 := by obtain ⟨k,hk⟩ := hOdd; omega
  have hV : (v:ℝ) = ((w/2:ℕ):ℝ)+2 := by dsimp only [v]; rw [Nat.cast_add,hHalf]; norm_num
  have hW : (6:ℝ) ≤ ((w/2:ℕ):ℝ) := by exact_mod_cast (show 6 ≤ w/2 by omega)
  have hGap : (0:ℝ)+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4 := by linarith
  have hGamma : (1:ℝ) < ((w/2:ℕ):ℝ)/4 := by linarith
  obtain ⟨K,hK,hRow⟩ := strict_width_quotient_comparison_recurrence_additive w v 0 U L
    D 0 A 1 (Nat.cast_nonneg D) (Nat.cast_nonneg A) hGamma hGap
    (.of_forall fun b J => by
      simpa only [zero_mul,Real.rpow_zero,pow_zero,one_mul,mul_one,Real.rpow_natCast] using hWeight b J)
    ordinary_coarse_count
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by omega) U hK ?_⟩
  filter_upwards [hRow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [neg_le_neg_iff,le_min_iff]
  exact ⟨by linarith,by linarith⟩

/-- A marked odd-width primitive affine action of width at least thirteen
and below the fixed cutoff. -/
def HasBoundedOddPrimitiveAffineAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ 13 ≤ w ∧ Odd w ∧ ∃ U : Subgroup (Perm (Fin w)),
    IsPreprimitive U (Fin w) ∧ (∃ N : Subgroup U,
      IsMinimalNormal N ∧ IsMulCommutative N) ∧ ∃ u, InducesLocalAction H u U

/-- The fixed-cutoff family has one earlier-degree row in both ambient parities. -/
theorem bounded_odd_primitive_affine_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedOddPrimitiveAffineAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) //
      13 ≤ w.val ∧ Odd w.val ∧ IsPreprimitive U (Fin w.val) ∧
      ∃ N : Subgroup U, IsMinimalNormal N ∧ IsMulCommutative N}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hRow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
    obtain ⟨hWidth,hOdd,hPrim,N,hN,hComm⟩ := t.2.property
    let : N.Normal := hN.normal
    let : IsMulCommutative N := hComm
    apply odd_primitive_affine_local_forward_row hOdd hWidth t.2.val hPrim N hN.ne_bot
    intro K hK hKN
    by_cases hbot : K = ⊥
    · exact Or.inl hbot
    · exact Or.inr (hN.eq_of_le hK hbot hKN)
  choose K hK hRow using hRow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hRow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedOddPrimitiveAffineAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hm (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨w,hw,hWidth,hOdd,U,hPrim,hN,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,U,hWidth,hOdd,hPrim,hN⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hm H).choose,H.val,(hm H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  simp only [mul_div_assoc,←Finset.sum_mul]
  rfl

/-- info: 'Erdos1162.bounded_odd_primitive_affine_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_odd_primitive_affine_forward_row

end Erdos1162
