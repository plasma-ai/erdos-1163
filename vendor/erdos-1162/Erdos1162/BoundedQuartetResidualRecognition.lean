module

public import Erdos1162.BoundedNonabelianMinimalBlocks
public import Erdos1162.BoundedPrimitivePredecessor
public import Erdos1162.EvenPrimitiveStrictCover
public import Erdos1162.QuartetOrbitRecognition
public import Erdos1162.ResidualQuartetRecurrence
public import Erdos1162.QuartetResidualCounts
public import Erdos1162.ActualOrbitCutoff

/-!
# Recognition of the bounded quartet residual

`QuartetResidualLocalExclusions U` lists local conditions on the minimal blocks of a transitive
action that still need separate bounded-order rows. `has_residual_quartet_orbit_of_marked_action`
shows that a marked action of width at least twelve satisfying these exclusions, in a group with
orbit cutoff `c` outside the semisimple-cover, nonabelian primitive and nonabelian minimal-block
rows, gives a three-, four- or six-quartet orbit. Under the coarse count
`|Sub(S_n)| ≤ 2^((1/16 + δ) n²)` for every `δ > 0` and large `n`,
`bounded_quartet_residual_forward_row` bounds the family ratio of the resulting
`BoundedQuartetResidualFamily c` by `K 2^(-n/256) / n` times the sum of earlier total ratios, for
all large `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- The local exclusions that still require separate bounded-order counting
rows. The tests refer to the original minimal blocks of the marked action. -/
structure QuartetResidualLocalExclusions {w : ℕ} (U : Subgroup (Perm (Fin w)))
    [IsPretransitive U (Fin w)] : Prop where
  noPrimitiveAffine : IsPreprimitive U (Fin w) →
    ∀ M : Subgroup U, M.Normal → M ≠ ⊥ →
      (∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) → ¬ IsMulCommutative M
  noPairOrTriple : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B), 4 ≤ Nat.card B
  affineFibreQuartet : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B) (M : Subgroup (inducedGroup (stabilizer U B) B)),
    M.Normal → M ≠ ⊥ →
      (∀ K : Subgroup (inducedGroup (stabilizer U B) B), K.Normal → K ≤ M → K = ⊥ ∨ K = M) → IsMulCommutative M →
      ∀ p d : ℕ, p.Prime → Nat.card B = p^d → 4 ≤ Nat.card B → Nat.card B = 4
  noLargeOddPower : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B),
    Nat.card B = 4 → ∀ p d : ℕ, p.Prime → p ≠ 2 → 5 ≤ p^d → ¬ p^d ∣ Nat.card (blockSystem U B)
  noLargeBinaryPower : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B),
    Nat.card B = 4 → ∀ d : ℕ, 3 ≤ d → Nat.card (blockSystem U B) ≠ 2^d
  noTwelveDivisor : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B),
    Nat.card B = 4 → ¬ 12 ∣ Nat.card (blockSystem U B)

private theorem group_nontrivial_of_pretransitive {G X : Type} [Group G] [MulAction G X]
    [IsPretransitive G X] [Nontrivial X] : Nontrivial G := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨g,hg⟩ := exists_smul_eq G x y
  refine ⟨⟨g,1,fun h => hxy ?_⟩⟩
  simpa only [h,one_smul] using hg

/-- A bounded marked action of width at least twelve lies in a literal
quartet row after the native nonabelian deletions and the listed local
exclusions. The original action and its marked support are used throughout. -/
theorem has_residual_quartet_orbit_of_marked_action
    {n w c : ℕ} {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))}
    [ht : IsPretransitive U (Fin w)] (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U)
    (hC : HasOrbitCutoff c H) (hw : 12 ≤ w)
    (hstrict : ¬ HasBoundedSemisimpleCoverAction c H)
    (hprim : ¬ HasBoundedNonabelianPrimitiveAction c H)
    (hblock : ¬ HasBoundedNonabelianMinimalBlockAction c H)
    (hex : QuartetResidualLocalExclusions U) :
    HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  classical
  let x : Fin w := ⟨0,by omega⟩
  let : Nontrivial (Fin w) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  have hwc : w < c := induced_transitive_width_lt_cutoff u x hu ht hC
  have hnp : ¬ IsPreprimitive U (Fin w) := by
    intro hP
    by_cases h12 : w = 12
    · subst w
      exact hstrict ⟨12,hwc,U,primitive_twelve_hasStrictSemisimpleCover U hP,u,hu⟩
    · let : Nontrivial U := group_nontrivial_of_pretransitive (X := Fin w)
      obtain ⟨M,hM,hMne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
      exact hprim ⟨w,by omega,hwc,U,⟨hP,M,hM,hmin,hex.noPrimitiveAffine hP M hM hMne hmin⟩,u,hu⟩
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hnp x
  let hP := hB.isPreprimitive_inducedGroup
  let := hP
  let : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (by decide : 1 < 2) hB.two_le_card)
  let : Nontrivial (inducedGroup (stabilizer U B) B) := group_nontrivial_of_pretransitive (X := B)
  obtain ⟨M,hM,hMne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup (inducedGroup (stabilizer U B) B)
  let := hM
  have hcomm : IsMulCommutative M := by
    by_contra hnc
    exact hblock ⟨w,hwc,U,⟨ht,x,B,hB,M,hM,hmin,hnc⟩,u,hu⟩
  let := hcomm
  let y : B := ⟨x,hB.mem⟩
  obtain ⟨p,d,hp,hpd⟩ := primitive_commutative_minimal_normal_degree_prime_power hP y M hMne hmin
  have hr : Nat.card B = 4 := hex.affineFibreQuartet x B hB M hM hMne hmin hcomm p d hp hpd
    (hex.noPairOrTriple x B hB)
  have hprod := hB.card_mul_card_blockSystem
  rw [hr,Nat.card_fin] at hprod
  have hs : 3 ≤ Nat.card (blockSystem U B) := by omega
  have hcounts := quartet_residual_counts_of_not_dvd_twelve hs
    (hex.noLargeOddPower x B hB hr) (hex.noLargeBinaryPower x B hB hr) (hex.noTwelveDivisor x B hB hr)
  exact has_quartet_orbit_of_induced_minimal_block u hu hB hr hcounts

/-- The residual after the bounded nonabelian marked rows, with one actual
orbit satisfying the remaining local exclusions. -/
def BoundedQuartetResidualFamily (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasOrbitCutoff c H ∧ ¬ HasBoundedSemisimpleCoverAction c H ∧
    ¬ HasBoundedNonabelianPrimitiveAction c H ∧ ¬ HasBoundedNonabelianMinimalBlockAction c H ∧
    ∃ (w : ℕ) (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n) (h : IsPretransitive U (Fin w)),
      letI := h
      12 ≤ w ∧ InducesLocalAction H u U ∧ QuartetResidualLocalExclusions U

/-- The actual residual family satisfies the native quartet forward row
under the ordinary coarse count. -/
theorem bounded_quartet_residual_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (BoundedQuartetResidualFamily c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨K,hK,hrow⟩ := residual_quartet_recurrence hcoarse
  refine ⟨K,hK,hrow.mono fun n hn => (familyRatio_mono n ?_).trans hn⟩
  intro H hH
  obtain ⟨hC,hstrict,hprim,hblock,w,U,u,ht,hw,hu,hex⟩ := hH
  let := ht
  exact has_residual_quartet_orbit_of_marked_action u hu hC hw hstrict hprim hblock hex

/-- info: 'Erdos1162.has_residual_quartet_orbit_of_marked_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms has_residual_quartet_orbit_of_marked_action

/-- info: 'Erdos1162.bounded_quartet_residual_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_quartet_residual_forward_row

end Erdos1162
