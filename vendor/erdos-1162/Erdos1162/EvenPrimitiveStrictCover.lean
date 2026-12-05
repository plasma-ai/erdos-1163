module

public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.PrimitiveCommutativeMinimalNormal

/-!
# Strict semisimple covers of even primitive groups

If `w ≥ 2` is even and is not a prime power, every primitive `U ≤ S_w` has a strict semisimple cover
(`primitive_even_hasStrictSemisimpleCover_of_not_prime_power`), in particular at degree twelve.
Assume that for every `δ > 0`, `|Sub(S_n)| ≤ 2^((1/16+δ)n²)` for all large `n`. For fixed primitive
`U ≤ S₁₂`, the family ratio for marked local action `U` is eventually bounded by a constant times
`2^(-n/256)/n` times the sum of subgroup ratios below `n` (`primitive_twelve_forward_row`).
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

/-- Primitive actions of even degree that is not a prime power have a
strict semisimple comparison on the remaining labels of a point stabilizer. -/
theorem primitive_even_hasStrictSemisimpleCover_of_not_prime_power
    {w : ℕ} (hw : 2 ≤ w) (he : Even w)
    (hwidth : ∀ p d : ℕ, p.Prime → w ≠ p^d)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) : HasStrictSemisimpleCover U := by
  classical
  let := hU
  let x : Fin w := ⟨0,by omega⟩
  let y : Fin w := ⟨1,by omega⟩
  obtain ⟨g,hg⟩ := exists_smul_eq U x y
  let : Nontrivial U := ⟨⟨g,1,by
    intro h
    rw [h,one_smul] at hg
    have hh := congrArg Fin.val hg
    exact Nat.zero_ne_one hh⟩⟩
  obtain ⟨M,hMn,hM,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hMn
  have hnc : ¬ IsMulCommutative M := by
    intro hm
    let := hm
    obtain ⟨p,d,hp,hd⟩ := primitive_commutative_minimal_normal_degree_prime_power hU x M hM hmin
    exact hwidth p d hp ((Nat.card_fin w).symm.trans hd)
  obtain ⟨D,C,p,hp,_⟩ := primitive_nonabelian_minimal_normal_cover (by omega) U hU M hmin hnc
  obtain ⟨k,hk⟩ := he
  exact HasStrictSemisimpleCover.of_quotient_cover U M D (by omega) C p hp

/-- Every primitive action on twelve points has a strict semisimple cover. -/
theorem primitive_twelve_hasStrictSemisimpleCover
    (U : Subgroup (Perm (Fin 12))) (hU : IsPreprimitive U (Fin 12)) : HasStrictSemisimpleCover U := by
  apply primitive_even_hasStrictSemisimpleCover_of_not_prime_power (by decide) (by decide) _ U hU
  intro p d hp h
  have h₂ : 2 ∣ p^d := h ▸ (by decide : 2 ∣ (12:ℕ))
  have h₃ : 3 ∣ p^d := h ▸ (by decide : 3 ∣ (12:ℕ))
  have htwo := (Nat.dvd_prime hp).mp ((by decide : Nat.Prime 2).dvd_of_dvd_pow h₂)
  have hthree := (Nat.dvd_prime hp).mp ((by decide : Nat.Prime 3).dvd_of_dvd_pow h₃)
  omega

/-- The primitive width-twelve comparison holds in both ambient parities
under the ordinary coarse subgroup bound. -/
theorem primitive_twelve_forward_row
    (U : Subgroup (Perm (Fin 12))) (hU : IsPreprimitive U (Fin 12))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  strict_semisimple_cover_forward_row U (primitive_twelve_hasStrictSemisimpleCover U hU) hcoarse

/-- info: 'Erdos1162.primitive_twelve_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_twelve_forward_row

end Erdos1162
