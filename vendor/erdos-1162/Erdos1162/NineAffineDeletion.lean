module

public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.MinimalDerivedHead
public import Erdos1162.NineAffineQuotientComparison
import Mathlib.Tactic.NormNum

/-!
# Forward rows for primitive affine nine-point orbits

Defines `IsPrimitiveAffineNineAction` for primitive subgroups of `S₉` with a nontrivial abelian
minimal normal subgroup and `HasPrimitiveAffineNineOrbit` for subgroups inducing such an action.
Assume that for every `δ > 0` the number of subgroups of `S_n` is eventually at most
`2^((1/16+δ)n²)`. Then `primitive_nine_affine_local_forward_row` for a fixed action and
`primitive_nine_affine_forward_row` for the whole family eventually bound the family ratio by
`K·2^(-n/256)/n` times the sum of the total ratios in smaller degrees.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem ternary_character_power_le (b : ℕ) :
    ((3:ℕ)^(b/3):ℝ) ≤ (2:ℝ)^((2/3:ℝ)*b) := by
  have hN : 3^(b/3) ≤ 2^(2*(b/3)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hR : ((3:ℕ)^(b/3):ℝ) ≤ (2:ℝ)^(2*(b/3)) := by exact_mod_cast hN
  have hdiv : (3:ℝ)*((b/3:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.mul_div_le b 3
  have hex : ((2*(b/3):ℕ):ℝ) ≤ (2/3:ℝ)*b := by
    push_cast
    linarith
  exact hR.trans ((Real.rpow_natCast _ _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex))

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- Both parity rows for a fixed primitive affine nine-point action use
one ternary character for full epimorphisms and a six-label comparator
for all proper quotient axes. -/
theorem primitive_nine_affine_local_forward_row
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  let : Group.IsSolvable U := primitive_nine_affine_solvable U hU N hne hmin
  obtain ⟨e⟩ := primitive_nine_translation_plane U hU N hne hmin
  obtain ⟨V,D,hcomp⟩ := primitive_nine_affine_quotient_maps_le U hU N hne hmin
  let χ : N →* Multiplicative (ZMod 3) :=
    (Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative (ZMod 3)) 0).comp e.toMonoidHom
  have hχ : ∃ z : N, χ z ≠ 1 := by
    let v : Multiplicative TernaryPlane := Multiplicative.ofAdd (fun _ => 1)
    refine ⟨e.symm v,?_⟩
    change (e (e.symm v)).toAdd 0 ≠ 0
    rw [e.apply_symm_apply]
    decide
  have hself := (primitive_commutative_normal_centralizer_eq hU (0 : Fin 9) N hne).le
  let A := Nat.card (U ≃* U)
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*Nat.card (OrbitQuotientMap J V) + (A:ℝ)*(2:ℝ)^((2/3:ℝ)*b) := by
    have hepi := solvable_minimal_self_centralizing_epimorphisms_le_prime_characters
      N hne hmin hself (by decide : Nat.Prime 3) J χ hχ
    have hcard := (hcomp b J).trans (Nat.add_le_add_right hepi _)
    have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*Nat.card (OrbitQuotientMap J V) + (A:ℝ)*((3:ℕ)^(b/3):ℝ) := by
      rw [add_comm]
      exact_mod_cast hcard
    exact hreal.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ternary_character_power_le b) (Nat.cast_nonneg A)))
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence_additive 9 6 0 U V
    D 0 A (2/3) (Nat.cast_nonneg D) (Nat.cast_nonneg A) (by norm_num) (by norm_num)
    (.of_forall fun b J => by
      simpa only [zero_mul,Real.rpow_zero,pow_zero,one_mul,mul_one] using hweight b J)
    hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by decide) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _
    (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_num

/-- A primitive affine nine-point action has a nontrivial commutative
minimal normal subgroup in the literal permutation group. -/
def IsPrimitiveAffineNineAction (U : Subgroup (Perm (Fin 9))) : Prop :=
  IsPreprimitive U (Fin 9) ∧
    ∃ N : Subgroup U, N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup U, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- A physical orbit with the primitive affine nine-point local action. -/
def HasPrimitiveAffineNineOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 9)), IsPrimitiveAffineNineAction U ∧ ∃ u, InducesLocalAction H u U

/-- The finite menu of actual primitive affine nine-point actions gives
the exponential earlier-degree row in both parities. -/
theorem primitive_nine_affine_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasPrimitiveAffineNineOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 9)) // IsPrimitiveAffineNineAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
    obtain ⟨ht,N,hN,hcomm,hne,hmin⟩ := t.property
    let := hN
    let := hcomm
    exact primitive_nine_affine_local_forward_row t.val ht N hne hmin hcoarse
  choose K hK hrow using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasPrimitiveAffineNineOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hm (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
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
  simp only [mul_div_assoc,← Finset.sum_mul]
  rfl

/-- info: 'Erdos1162.primitive_nine_affine_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nine_affine_forward_row

end Erdos1162
