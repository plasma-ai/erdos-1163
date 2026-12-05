module

public import Erdos1162.OutsideEvenOrbitRecognition
public import Erdos1162.MinimalBlock
public import Erdos1162.ImprimitiveEmbedding
public import Erdos1162.EvenPrimitiveStrictCover

/-!
# Axes of nonbinary transitive eight-point actions

An imprimitive transitive nonbinary subgroup of `S₈` has a minimal block system with nonbinary top
on four pairs or nonbinary component on a quartet. `primitive_eight_strict_or_affine` gives a strict
semisimple cover or a regular elementary abelian minimal normal subgroup of order eight for
primitive actions. If for every `δ > 0` the subgroup count of `S_n` is eventually at most
`2^((1/16+δ)n²)`, `nonabelian_primitive_eight_forward_row` gives an eventual exponential forward
bound for orbits with primitive eight-point action and a nonabelian minimal normal subgroup.
-/

public section

open Equiv Filter MulAction
open scoped IsMulCommutative BigOperators Pointwise

namespace Erdos1162

private theorem binary_of_two_labels {X : Type} [Finite X] (h : Nat.card X = 2)
    (G : Subgroup (Perm X)) : IsPGroup 2 G := by
  apply IsPGroup.of_card_dvd_pow (n := 1)
  simpa only [Nat.card_perm,h,Nat.factorial_two,pow_one] using G.card_subgroup_dvd_card

private theorem binary_of_block_factors {U : Subgroup (Perm (Fin 8))}
    [IsPretransitive U (Fin 8)] {B : Set (Fin 8)} (hB : IsMinimalBlock U (0 : Fin 8) B)
    (hC : IsPGroup 2 (inducedGroup (stabilizer U B) B))
    (hT : IsPGroup 2 (inducedGroup U (blockSystem U B))) :
    IsPGroup 2 U := by
  let C := inducedGroup (stabilizer U B) B
  let T := inducedGroup U (blockSystem U B)
  let G := WreathProduct C T (blockSystem U B)
  obtain ⟨a,ha⟩ := hC.exists_card_eq
  obtain ⟨b,hb⟩ := hT.exists_card_eq
  have hG : IsPGroup 2 G := IsPGroup.of_card (n := a*Nat.card (blockSystem U B)+b) (by
    change Nat.card (WreathProduct C T (blockSystem U B)) = _
    rw [WreathProduct.card,show Nat.card C = 2^a from ha,show Nat.card T = 2^b from hb,pow_add,pow_mul])
  obtain ⟨t⟩ : Nonempty (Transversal U hB.canonicalLabelling.baseLabel) := inferInstance
  exact hG.of_injective (hB.canonicalLabelling.imprimitiveEmbedding t)
    (hB.canonicalLabelling.imprimitiveEmbedding_injective t)

/-- The top on four pairs or the component on two quartets has nonbinary order. -/
theorem nonbinary_eight_imprimitive_axes (U : Subgroup (Perm (Fin 8)))
    [IsPretransitive U (Fin 8)] (hn : ¬ IsPGroup 2 U) (hp : ¬ IsPreprimitive U (Fin 8)) :
    ∃ B : Set (Fin 8), IsMinimalBlock U (0 : Fin 8) B ∧
      ((Nat.card B = 2 ∧ Nat.card (blockSystem U B) = 4 ∧
        ¬ IsPGroup 2 (inducedGroup U (blockSystem U B))) ∨
      (Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 2 ∧ ¬ IsPGroup 2 (inducedGroup (stabilizer U B) B))) := by
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hp (0 : Fin 8)
  have hF := hB.two_le_card
  have hP := hB.two_le_card_blockSystem
  have h := hB.card_mul_card_blockSystem
  rw [Nat.card_fin] at h
  have hd : Nat.card B ∣ 8 := ⟨_,h.symm⟩
  have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hcases : Nat.card B = 2 ∧ Nat.card (blockSystem U B) = 4 ∨
      Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 2 := by
    interval_cases Nat.card B <;> omega
  refine ⟨B,hB,?_⟩
  rcases hcases with ⟨hf,hp⟩ | ⟨hf,hp⟩
  · exact Or.inl ⟨hf,hp,fun hT => hn (binary_of_block_factors hB (binary_of_two_labels hf _) hT)⟩
  · exact Or.inr ⟨hf,hp,fun hC => hn (binary_of_block_factors hB hC (binary_of_two_labels hp _))⟩

/-- Every primitive eight-point action has either a strict quotient comparison
or an actual regular abelian minimal normal subgroup of order eight. -/
theorem primitive_eight_strict_or_affine (U : Subgroup (Perm (Fin 8)))
    (hp : IsPreprimitive U (Fin 8)) :
    HasStrictSemisimpleCover U ∨ ∃ M : Subgroup U, M.Normal ∧ M ≠ ⊥ ∧ IsMulCommutative M ∧
      Nat.card M = 8 ∧ (∀ m : M, m^2 = 1) ∧ (∀ x : Fin 8, Function.Bijective (fun m : M => m • x)) ∧
      ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M := by
  let := hp
  obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 8) 1
  let : Nontrivial U := ⟨⟨g,1,fun h => by rw [h,one_smul] at hg; contradiction⟩⟩
  obtain ⟨M,hMn,hM,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hMn
  by_cases hc : IsMulCommutative M
  · let := hc
    let e (x : Fin 8) := primitive_commutative_normal_eval_equiv hp x M hM
    have hcard := (Nat.card_congr (e 0)).trans (Nat.card_fin 8)
    obtain ⟨p,hp',hd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal M hM hmin
    rw [hcard] at hd
    have hp2 := hp'.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
    have hpEq := (Nat.dvd_prime Nat.prime_two).mp hp2
    have htwo : p = 2 := hpEq.resolve_left hp'.ne_one
    subst p
    exact Or.inr ⟨M,hMn,hM,hc,hcard,fun m => Subtype.ext (by simpa using hpow m m.property),
      fun x => (e x).bijective,hmin⟩
  obtain ⟨D,C,p,hp',_⟩ := primitive_nonabelian_minimal_normal_cover (by decide) U hp M hmin hc
  exact Or.inl (HasStrictSemisimpleCover.of_quotient_cover U M D (by decide) C p hp')

/-- The entire width-eight primitive family with a nonabelian minimal normal
subgroup satisfies a single forward bound in both ambient parities. -/
theorem nonabelian_primitive_eight_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ (U : Subgroup (Perm (Fin 8))),
        IsPreprimitive U (Fin 8) ∧ (∃ M : Subgroup U, M.Normal ∧
          (∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧ ¬ IsMulCommutative M) ∧
        ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨K,hK,hrow⟩ := bounded_semisimple_cover_forward_row 9 hcoarse
  refine ⟨K,hK,hrow.mono fun n hn => (familyRatio_mono n ?_).trans hn⟩
  rintro H ⟨U,hp,⟨M,hMn,hmin,hnc⟩,u,hu⟩
  let := hMn
  obtain ⟨D,C,p,hp',_⟩ := primitive_nonabelian_minimal_normal_cover (by decide) U hp M hmin hnc
  exact ⟨8,by decide,U,HasStrictSemisimpleCover.of_quotient_cover U M D (by decide) C p hp',u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.nonbinary_eight_imprimitive_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonbinary_eight_imprimitive_axes

/-- info: 'Erdos1162.primitive_eight_strict_or_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_eight_strict_or_affine

/-- info: 'Erdos1162.nonabelian_primitive_eight_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonabelian_primitive_eight_forward_row
