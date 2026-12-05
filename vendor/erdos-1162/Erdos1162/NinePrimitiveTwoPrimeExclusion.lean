module

public import Erdos1162.NineBinarySylowBound
public import Erdos1162.NinePerfectActions
public import Erdos1162.NinePrimitiveRecognition
public import Erdos1162.NineInvolutionExclusion
public import Erdos1162.SmallSylowObstruction
import Erdos1162.MinimalNormalSubgroup
import Mathlib.Tactic.Ring

/-!
# Forward row for primitive nine-point orbits

`primitive_nine_nonabelian_minimal_normal_not_two_prime` excludes orders `2^a·3^b` for nonabelian
minimal normal subgroups of primitive subgroups of `S₉`, so `primitive_nine_affine_or_strict_cover`
gives the affine or strict semisimple cover alternatives. Assume that for every `δ > 0` the subgroup
count of `S_n` is eventually at most `2^((1/16+δ)n²)`. Then `primitive_nine_forward_row` eventually
bounds the family ratio for subgroups with a primitive nine-point orbit by `C·2^(-n/256)/n` times
the sum of the total ratios in smaller degrees.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- No nonabelian minimal normal subgroup of a primitive nine-point action
has order divisible only by two and three. -/
theorem primitive_nine_nonabelian_minimal_normal_not_two_prime
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (M : Subgroup U) [M.Normal]
    (hmin : ∀ N : Subgroup U, N.Normal → N ≤ M → N = ⊥ ∨ N = M)
    (hnc : ¬ IsMulCommutative M) (a b : ℕ) :
    Nat.card M ≠ 2^a*3^b := by
  intro horder
  let : IsPretransitive M (Fin 9) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  let : Group.IsPerfect M := isPerfect_of_minimal M hnc hmin
  let f := toPermHom M (Fin 9)
  have hf : Function.Injective f := toPerm_injective
  let e := MonoidHom.ofInjective hf
  let G := f.range
  let : Group.IsPerfect G := Group.IsPerfect.ofSurjective e.surjective
  let : IsPretransitive G (Fin 9) := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := exists_smul_eq M x y
    exact ⟨e g,hg⟩
  have he : Nat.card M = Nat.card G := Nat.card_congr e.toEquiv
  have hG : Nat.card G = 2^a*3^b := he.symm.trans horder
  have hfive : ¬ 5 ∣ Nat.card G := by
    rw [hG]
    intro h
    have h5 : Nat.Prime 5 := by decide
    rcases h5.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 5 ∣ 2) (h5.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 5 ∣ 3) (h5.dvd_of_dvd_pow h)
  obtain ⟨h3,h5⟩ := perfect_transitive_nine_cycle_exclusions G hfive
  have hfour := no_support_four_involution_of_transitive_nine G h3 h5
  have hD : Nat.card G ∣ 8*3^b :=
    nine_group_card_dvd_eight_mul_three_pow_of_no_support_four G
      (perfect_nine_le_alternating G) hfour hG
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  have hc : ¬ IsMulCommutative D.T := isCenterless_iff_not_isMulCommutative.mp inferInstance
  let i : Fin D.n := ⟨0,D.n_pos⟩
  let p := (Pi.evalMonoidHom (fun _ : Fin D.n => D.T) i).comp D.equiv.toMonoidHom
  have hp : Function.Surjective p := by
    intro s
    exact ⟨D.equiv.symm (fun _ => s),by simp [p]⟩
  exact nonabelianSimple_not_card_dvd_eight_mul_three_pow hc b
    ((Subgroup.card_dvd_of_surjective hp).trans (he.symm ▸ hD))

/-- Every primitive nine-point action is covered by the affine or strict
semisimple comparison. -/
theorem primitive_nine_affine_or_strict_cover
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9)) :
    IsPrimitiveAffineNineAction U ∨ HasStrictSemisimpleCover U := by
  rcases primitive_nine_affine_or_strict_cover_or_two_prime U hU with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨M,hM,hnc,hmin,a,b,horder⟩ := h
    let := hM
    exact (primitive_nine_nonabelian_minimal_normal_not_two_prime U hU M hmin hnc a b horder).elim

/-- A literal primitive action on a marked nine-point orbit. -/
def HasPrimitiveNineOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 9)), IsPreprimitive U (Fin 9) ∧ ∃ u, InducesLocalAction H u U

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- All primitive nine-point actions satisfy the same finite-width forward
estimate in both ambient parities. -/
theorem primitive_nine_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasPrimitiveNineOrbit ≤
        C*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨A,hA,ha⟩ := primitive_nine_affine_forward_row hcoarse
  obtain ⟨B,hB,hb⟩ := bounded_semisimple_cover_forward_row 10 hcoarse
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  let P := HasPrimitiveAffineNineOrbit (n := n)
  let Q := HasBoundedSemisimpleCoverAction 10 (n := n)
  have hmark (H : Subgroup (Perm (Fin n))) (h : HasPrimitiveNineOrbit H) : P H ∨ Q H := by
    obtain ⟨U,hU,u,hu⟩ := h
    rcases primitive_nine_affine_or_strict_cover U hU with h | h
    · exact Or.inl ⟨U,h,u,hu⟩
    · exact Or.inr ⟨9,by decide,U,h,u,hu⟩
  have hsplit : subgroupFamilyRatio n (fun H => P H ∨ Q H) ≤
      subgroupFamilyRatio n P + subgroupFamilyRatio n Q := by
    rw [← familyRatio_split n (fun H => P H ∨ Q H) P]
    exact add_le_add (familyRatio_mono n (fun _ h => h.2))
      (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
  exact ((familyRatio_mono n hmark).trans hsplit).trans ((add_le_add ha hb).trans_eq (by ring))

/-- info: 'Erdos1162.primitive_nine_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nine_forward_row

end Erdos1162
