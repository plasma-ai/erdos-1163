module

public import Erdos1162.MixedCyclicFourRankSum
public import Erdos1162.MixedCyclicFourSubgroupLifts
public import Erdos1162.MixedEvenCriticalKernelChart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Count of mixed even critical profile subgroups

For an even profile `p` of rank `r` and `a > 0` cyclic-four blocks,
`card_fullMixedEvenCriticalProjections_le` bounds the number of subgroups of
`ProfileActionProduct p × CyclicFourPower a` with full mixed projections by
`64·|Sub(K^a)|·(r+a+1)·(|EvenQuadraticBlock p|+1)·2^{92-(r+2a)/2}·|Sub(K^{r+2a})|` over
`K = ZMod 2`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos1162

local notation "K" => ZMod 2

private abbrev MixedProfileSubgroups {r : ℕ} (p : ↥(profileFiber r false)) (a : ℕ) :=
  {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
    HasFullMixedEvenCriticalProjections p a J}

private theorem mixed_profile_quadratic_rank {r : ℕ} (p : ↥(profileFiber r false)) :
    2*Fintype.card (EvenQuadraticBlock p) ≤ r := by
  have he : Module.finrank K (EvenCriticalFreeCoordinates p) +
      ∑ i : EvenQuadraticBlock p, Module.finrank K
        (Fin (profileOrbitRank i.val.1) → K) = r := by
    simpa only [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod,
      Module.finrank_pi_fintype] using (evenCriticalQuotientChart p).finrank_eq.symm
  have h : 2*Fintype.card (EvenQuadraticBlock p) ≤
      ∑ i : EvenQuadraticBlock p, Module.finrank K (Fin (profileOrbitRank i.val.1) → K) := by
    calc
      _ = ∑ _i : EvenQuadraticBlock p, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => profile_quadratic_block_two_le_rank i.val.1 i.property
  exact h.trans ((Nat.le_add_left _ _).trans_eq he)

private theorem mixed_profile_card_le_full {r a : ℕ} (p : ↥(profileFiber r false)) :
    Nat.card (MixedProfileSubgroups p a) ≤ Nat.card
      (FullMixedCyclicFourSubgroup (mixedEvenCriticalBinaryQuotient p a)
        (mixedEvenCriticalQuotientChart p a)) := by
  let f := mixedEvenCriticalBinaryQuotient p a
  let e := mixedEvenCriticalQuotientChart p a
  let code (J : MixedProfileSubgroups p a) : FullMixedCyclicFourSubgroup f e := by
    refine ⟨J.val,?_,?_⟩
    · intro i v
      obtain ⟨g,hg⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) v
      obtain ⟨x,hx⟩ := J.property.2 i g
      change x.val.2.toAdd i = g at hx
      refine ⟨x,?_⟩
      change (mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a x.val).toAdd).1.2 i = v
      rw [mixedEvenCriticalQuotientChart_apply_quotient]
      change (cyclicFourPacketParity a x.val.2).toAdd i = v
      rw [cyclicFourPacketParity_apply,hx]
      exact hg
    · intro i v
      obtain ⟨g,hg⟩ := (profileBlock i.val.1).quotient_surjective (Multiplicative.ofAdd v)
      obtain ⟨x,hx⟩ := J.property.1 i.val g
      change x.val.1 i.val = g at hx
      refine ⟨x,?_⟩
      change (mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a x.val).toAdd).2 i = v
      rw [mixedEvenCriticalQuotientChart_apply_quotient,evenCriticalQuotientChart_snd_apply]
      change configurationProjection p i.val (evenCriticalBinaryQuotient p x.val.1).toAdd = v
      rw [evenCriticalBinaryQuotient_coordinate,hx,hg]
      rfl
  exact Nat.card_le_card_of_injective code (fun _ _ h => Subtype.ext
    (congrArg (fun J : FullMixedCyclicFourSubgroup f e => J.val) h))

private theorem mixed_profile_card_le_incidence {r a : ℕ} (p : ↥(profileFiber r false)) :
    (Nat.card (MixedProfileSubgroups p a) : ℝ) ≤
      mixedCyclicFourIncidence (mixedEvenCriticalQuotientChart p a) (evenCriticalQuadratics p) := by
  let f := mixedEvenCriticalBinaryQuotient p a
  let e := mixedEvenCriticalQuotientChart p a
  let q := evenCriticalQuadratics p
  let κ := mixedEvenCriticalKernelEquiv p a
  apply (Nat.cast_le.mpr (mixed_profile_card_le_full (a := a) p)).trans
  have h := Nat.cast_le (α := ℝ).mpr
    (card_fullMixedCyclicFourSubgroup_le (a := a) (d := r+a)
      (G := ProfileActionProduct p × CyclicFourPower a)
      (W := EvenCriticalFreeCoordinates p) (ι := EvenQuadraticBlock p)
      (V := fun i => Fin (profileOrbitRank i.val.1) → K)
      f κ e q (mixedEvenCriticalSquareCoordinate p a))
  simp only [Nat.cast_sum,apply_ite,Nat.cast_pow,Nat.cast_zero,Nat.cast_ofNat] at h
  exact h

/-- The actual mixed profile product satisfies the exponential fixed-profile
count, with the only light cost coming from the pure relation spaces. -/
theorem card_fullMixedEvenCriticalProjections_le {r a : ℕ} (ha : 0 < a)
    (p : ↥(profileFiber r false)) :
    (Nat.card {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
      HasFullMixedEvenCriticalProjections p a J} : ℝ) ≤
      64*(Nat.card (Submodule K (Fin a → K)) : ℝ)*(r+a+1)*
        (Fintype.card (EvenQuadraticBlock p)+1)*(2 : ℝ)^(92-(r+2*a : ℝ)/2)*
          Nat.card (Submodule K (Fin (r+2*a) → K)) := by
  apply (mixed_profile_card_le_incidence (a := a) p).trans
  have hc : 2*Fintype.card (EvenQuadraticBlock p) ≤ r+a-a := by
    rw [Nat.add_sub_cancel]
    exact mixed_profile_quadratic_rank p
  have h := mixedCyclicFourIncidence_le (a := a) (d := r+a)
    (W := EvenCriticalFreeCoordinates p) (ι := EvenQuadraticBlock p)
    (V := fun i => Fin (profileOrbitRank i.val.1) → K) ha hc (mixedEvenCriticalQuotientChart p a) (evenCriticalQuadratics p)
    (fun i => profile_quadratic_block_two_le_rank i.val.1 i.property)
    (evenCriticalQuadratics_fibre_bound p)
  rw [show r+a+a = r+2*a by omega] at h
  push_cast at h
  have he : (r : ℝ)+a+a = r+2*a := by ring
  simpa only [he] using h

/-- info: 'Erdos1162.card_fullMixedEvenCriticalProjections_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_fullMixedEvenCriticalProjections_le

end Erdos1162
