module

public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.PrimeDegreeNormalQuotient
public import Erdos1162.PrimitiveCommutativeMinimalNormal

/-!
# Strict semisimple covers in prime degree

A primitive group of prime degree `p ≥ 5` with a nonabelian minimal normal subgroup has a strict
semisimple cover on two fewer labels
(`prime_degree_nonabelian_minimal_normal_hasStrictSemisimpleCover`), so a transitive group of prime
degree `p ≥ 5` has a normal subgroup of order `p` or a strict semisimple cover
(`prime_degree_normal_cycle_or_strict_cover`). Under the coarse subgroup bound,
`prime_degree_nonabelian_minimal_normal_forward_row` shows that the family ratio of subgroups
inducing such a nonabelian action is eventually at most `K·2^(-n/256)/n` times the sum of the total
ratios in smaller degrees.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- A prime-degree permutation action with a nonabelian minimal normal
subgroup has a strict semisimple cover on two fewer labels. -/
theorem prime_degree_nonabelian_minimal_normal_hasStrictSemisimpleCover
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (U : Subgroup (Perm (Fin p))) (hU : IsPreprimitive U (Fin p)) (E : Subgroup U) [E.Normal]
    (hmin : ∀ M : Subgroup U, M.Normal → M ≤ E → M = ⊥ ∨ M = E)
    (hnc : ¬ IsMulCommutative E) : HasStrictSemisimpleCover U := by
  classical
  let : IsPretransitive E (Fin p) := primitive_nonabelian_normal_isPretransitive U hU E hnc
  let : Group.IsPerfect E := isPerfect_of_minimal E hnc hmin
  let Q := U ⧸ E
  have hq : Nat.card Q ≤ p-2 := by
    have h := prime_degree_perfect_normal_transitive_quotient_card_le hp E
    change 2*Nat.card Q ≤ p-1 at h
    omega
  let : Fintype Q := Fintype.ofFinite _
  let i : Q ↪ Fin (p-2) := (Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_fin,Nat.card_eq_fintype_card] using hq)).some
  let f : Q →* Perm (Fin (p-2)) := (Perm.viaEmbeddingHom i).comp (MulAction.toPermHom Q Q)
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp MulAction.toPerm_injective
  let e := MonoidHom.ofInjective hf
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal E hnc hmin
  have hwidth : p-2 < 2*(p/2) := by omega
  exact HasStrictSemisimpleCover.of_quotient_cover U E D hwidth f.range e.symm.toMonoidHom e.symm.surjective

/-- A transitive action of prime degree at least five either has a normal
regular subgroup or admits a strict semisimple cover. -/
theorem prime_degree_normal_cycle_or_strict_cover
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (U : Subgroup (Perm (Fin p))) [IsPretransitive U (Fin p)] :
    (∃ M : Subgroup U, M.Normal ∧ Nat.card M = p) ∨ HasStrictSemisimpleCover U := by
  let x : Fin p := ⟨0,hp.pos⟩
  have hdiv : p ∣ Nat.card U := by
    have h := (stabilizer U x).index_dvd_card
    rwa [index_stabilizer_of_transitive,Nat.card_fin] at h
  let : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hdiv))
  have hP : IsPreprimitive U (Fin p) := IsPreprimitive.of_prime_card (by simpa only [Nat.card_fin] using hp)
  obtain ⟨M,hMn,hM,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hMn
  by_cases hcomm : IsMulCommutative M
  · let := hcomm
    exact Or.inl ⟨M,hMn,(Nat.card_congr (primitive_commutative_normal_eval_equiv hP x M hM)).trans (Nat.card_fin p)⟩
  · exact Or.inr (prime_degree_nonabelian_minimal_normal_hasStrictSemisimpleCover hp hp5 U hP M hmin hcomm)

/-- The strict semisimple cover counts a nonabelian prime-degree local
action in both ambient parities under the global coarse subgroup bound. -/
theorem prime_degree_nonabelian_minimal_normal_forward_row
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (U : Subgroup (Perm (Fin p))) (hU : IsPreprimitive U (Fin p)) (E : Subgroup U) [E.Normal]
    (hmin : ∀ M : Subgroup U, M.Normal → M ≤ E → M = ⊥ ∨ M = E)
    (hnc : ¬ IsMulCommutative E)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  strict_semisimple_cover_forward_row U
    (prime_degree_nonabelian_minimal_normal_hasStrictSemisimpleCover hp hp5 U hU E hmin hnc) hcoarse

/-- info: 'Erdos1162.prime_degree_normal_cycle_or_strict_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_degree_normal_cycle_or_strict_cover

/-- info: 'Erdos1162.prime_degree_nonabelian_minimal_normal_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_degree_nonabelian_minimal_normal_forward_row

end Erdos1162
