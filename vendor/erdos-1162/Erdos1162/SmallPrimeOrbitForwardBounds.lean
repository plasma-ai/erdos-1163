module

public import Erdos1162.AdditiveShortOrbitComparison
public import Erdos1162.EvenTwoLabelComparator
public import Erdos1162.OddComparatorInstances
public import Erdos1162.SevenActionDeletion
public import Erdos1162.SplitPrimeActionDeletion
import all Erdos1162.FiveActionDeletion
import all Erdos1162.SplitPrimeActionDeletion

/-!
# Forward bounds for transitive orbits of five, seven and eleven points

For `p = 5`, `7` and `11`, the subgroups with a transitive orbit of `p` points satisfy the even
polynomial forward bound, and the odd one when the even remainder has polynomial forward bounds
(`transitive_five_polynomial`, `transitive_seven_polynomial`, `transitive_eleven_polynomial`). The
five-point case combines the affine and semisimple actions, and the eleven-point comparison charges
the exterior degree and a seven-label affine quotient.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem prime_transitive_polynomial_of_normal_cycle {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hcycle : ∀ (U : Subgroup (Perm (Fin p))) (P : Subgroup U) [P.Normal], Nat.card P = p →
      EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
        (EvenRemainderHasPolynomialForwardBounds →
          OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U))) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit p H) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit p H)) := by
  let T := {U : Subgroup (Perm (Fin p)) // IsPretransitive U (Fin p)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound (P t)) := by
    let := t.property
    rcases prime_degree_normal_cycle_or_strict_cover hp h5 t.val with hN | hC
    · obtain ⟨N,hN,hcard⟩ := hN
      let := hN
      exact hcycle t.val N hcard
    · obtain ⟨v,hv,C,D,d,h⟩ := hasTwoLabelComparator_of_odd_strict_cover hpOdd t.val hC
      exact ⟨even_short_comparator_polynomial (by omega) _ C h,
        fun _ => odd_short_comparator_polynomial hv _ C h⟩
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n))) (h : HasTransitiveOrbit p H) : ∃ t : T, P t n H := by
    obtain ⟨U,hU,u,hu⟩ := h
    exact ⟨⟨U,hU⟩,u,hu⟩
  exact ⟨(even_family_polynomial_exists_finite P (fun t => (hrow t).1)).mono (fun n _ => hmark n),
    fun heven => (odd_family_polynomial_exists_finite P (fun t => (hrow t).2 heven)).mono
      (fun n _ => hmark n)⟩

/-- The five-point affine and semisimple cases both have native forward
bounds. The odd affine comparison can use the even remainder. -/
theorem transitive_five_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 5 H) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 5 H)) :=
  prime_transitive_polynomial_of_normal_cycle (by decide) (by decide) normal_five_cycle_local_action_polynomial

/-- The seven-point action has a polynomial bound in each ambient parity. -/
theorem transitive_seven_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 7 H) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 7 H)) := by
  apply prime_transitive_polynomial_of_normal_cycle (by decide) (by decide)
  intro U P _ hcard
  obtain ⟨V,D,hV⟩ := normal_cycle_seven_quotient_comparison U P hcard
  obtain ⟨K,hK,h⟩ := seven_additive_quotient_comparison_forward_row U V D hV
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
    fun _ => exponential_average_odd_polynomial hK
      (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩

private theorem normal_prime_cycle_short_polynomial {p v : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpow : p ≤ 2^(p/2)) (hv : v+2 ≤ p)
    (f : (ZMod p)ˣ →* Perm (Fin v)) (hf : Function.Injective f)
    (U : Subgroup (Perm (Fin p))) (P : Subgroup U) [P.Normal] (hP : Nat.card P = p) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding hp U P hP
  let g := f.comp j
  let V := g.range
  have hg : Function.Injective g := hf.comp hj
  let D := Nat.card (U ≃* U)+1
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*(2:ℝ)^((1/2:ℝ)*b) + Nat.card (OrbitQuotientMap J V) := by
    let π := QuotientGroup.mk' P
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
    have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
      rw [QuotientGroup.ker_mk' P]
      exact normal_prime_cycle_le_nontrivial_normal hp U P hP N hN hne
    have hsplit := card_orbitQuotientMap_le_of_ker_le J π hπ hker
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hg)] at hsplit
    have hcount := hsplit.trans
      (Nat.add_le_add_left (normal_prime_cycle_epimorphisms_le hp U P hP J)
        (Nat.card (OrbitQuotientMap J V)))
    rw [add_comm]
    refine (show _ ≤ (Nat.card (OrbitQuotientMap J V):ℝ)+(D:ℝ)*(p^(b/p):ℝ) by
      exact_mod_cast hcount).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prime_power_floor_le_half hpow) (Nat.cast_nonneg D))
  have hp' : (3:ℝ) ≤ ((p/2:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ p/2 by omega)
  obtain ⟨K,hK,h⟩ := additive_short_orbit_comparison_forward_row hv U V (D:ℝ) (1/2)
    (by positivity) (by norm_num) (by linarith) hweight
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
    exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩

/-- The eleven-point comparison charges the exterior degree and its
seven-label affine quotient at strictly smaller ambient degrees. -/
theorem transitive_eleven_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 11 H) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 11 H)) := by
  have hp : Nat.Prime 11 := by decide
  obtain ⟨f,hf⟩ := prime_unit_action_of_coprime_factors (a := 2) (b := 5) hp (by decide) (by decide)
  apply prime_transitive_polynomial_of_normal_cycle hp (by decide)
  intro U P _ hP
  obtain ⟨heven,hodd⟩ := normal_prime_cycle_short_polynomial hp (by decide) (by decide) (by decide) f hf U P hP
  exact ⟨heven,fun _ => hodd⟩

end Erdos1162

/-- info: 'Erdos1162.transitive_five_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_five_polynomial

/-- info: 'Erdos1162.transitive_seven_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_seven_polynomial

/-- info: 'Erdos1162.transitive_eleven_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_eleven_polynomial
