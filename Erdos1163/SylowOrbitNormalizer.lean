module

public import Erdos1163.SylowNormalizerTransitivity
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Normalizers stabilizing a Sylow orbit

Let `P` be a Sylow `p`-subgroup of order `p` whose normalizer acts transitively on the fixed points
of `P`. If fewer than `p` times as many points are moved as fixed, then for every fixed point `a`
and every moved point `y`, some normalizer element preserves the `P`-orbit of `y` and moves `a`
(`exists_normalizer_stabilizes_orbit_moves_fixedPoint`).
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1163

/-- When the number of moved points is less than `p` times the number of
fixed points, the stabilizer of each nontrivial orbit of a Sylow `p` subgroup
of order `p` moves any chosen point in the transitive fixed-point action. -/
theorem exists_normalizer_stabilizes_orbit_moves_fixedPoint {G X : Type*} [Group G] [Finite G]
    [Finite X] [MulAction G X] {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p) :
    let N := Subgroup.normalizer (P : Set G)
    let F := normalizerFixedPoints (X := X) (P : Subgroup G)
    IsPretransitive N F → Nat.card (Fᶜ : SubMulAction N X) < p * Nat.card F →
    ∀ (a : F) (y : X), y ∉ (F : Set X) →
      ∃ n : N, n • orbit (P : Subgroup G) y = orbit (P : Subgroup G) y ∧ n • a ≠ a := by
  classical
  dsimp only
  intro htrans hsmall a y hy
  let N := Subgroup.normalizer (P : Set G)
  let F := normalizerFixedPoints (X := X) (P : Subgroup G)
  let K := (P : Subgroup G).subgroupOf N
  let _ : K.Normal := Subgroup.normal_in_normalizer (H := (P : Subgroup G))
  let _ : IsPretransitive N F := htrans
  have hPN : (P : Subgroup G) ≤ N := Subgroup.le_normalizer
  have hK : Nat.card K = p := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPN).toEquiv).trans hP
  let Y := orbit N y
  let b : Y := ⟨y, mem_orbit_self y⟩
  let B : Set Y := orbit K b
  have hBcard : B.ncard = p := by
    have hdiv : B.ncard ∣ p := by
      rw [← index_stabilizer, ← hK]
      exact (stabilizer K b).index_dvd_card
    have hnot : B.ncard ≠ 1 := by
      change ¬ ∀ u : P, u • y = y at hy
      obtain ⟨u, hu⟩ := not_forall.mp hy
      let k : K := ⟨⟨u.val, hPN u.property⟩, u.property⟩
      have hk : k • b ≠ b := fun he => hu (congrArg Subtype.val he)
      exact ((Set.one_lt_ncard (Set.toFinite B)).mpr
        ⟨k • b, ⟨k, rfl⟩, b, mem_orbit_self b, hk⟩).ne'
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hdiv).resolve_left hnot
  have hY : Nat.card Y ≤ Nat.card (Fᶜ : SubMulAction N X) := by
    change Y.ncard ≤ ((F : Set X)ᶜ).ncard
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨n, rfl⟩
    exact (Fᶜ : SubMulAction N X).smul_mem n hy
  have hprod : p * (stabilizer N B).index = Nat.card Y := by
    have h := (IsBlock.orbit_of_normal (N := K) b).ncard_block_mul_ncard_orbit_eq (nonempty_orbit b)
    rw [hBcard, ← index_stabilizer] at h
    exact h
  have hindex : (stabilizer N B).index < Nat.card F := by
    by_contra! h
    exact hsmall.not_ge ((Nat.mul_le_mul_left _ h).trans (hprod.le.trans hY))
  have hne : ¬ stabilizer N B ≤ stabilizer N a := by
    intro hle
    exact hindex.not_ge ((index_stabilizer_of_transitive N a).symm.trans_le
      (Subgroup.index_antitone hle))
  obtain ⟨n, hn, hna⟩ := IsConcreteLE.not_le_iff_exists.mp hne
  have himage : (Subtype.val : Y → X) '' B = orbit (P : Subgroup G) y := by
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨(Subgroup.subgroupOfEquivOfLe hPN) k, rfl⟩
    · rintro ⟨u, rfl⟩
      let k := (Subgroup.subgroupOfEquivOfLe hPN).symm u
      exact ⟨k • b, ⟨k, rfl⟩, rfl⟩
  have hsmul : (Subtype.val : Y → X) '' (n • B) = n • ((Subtype.val : Y → X) '' B) := by
    change (Subtype.val : Y → X) '' ((fun z : Y => n • z) '' B) =
      (fun z : X => n • z) '' ((Subtype.val : Y → X) '' B)
    rw [Set.image_image, Set.image_image]
    rfl
  have hnB : n • B = B := mem_stabilizer_iff.mp hn
  refine ⟨n, ?_, fun he => hna (mem_stabilizer_iff.mpr he)⟩
  rw [← himage, ← hsmul, hnB]

end Erdos1163
