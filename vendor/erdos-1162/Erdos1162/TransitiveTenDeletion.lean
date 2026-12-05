module

public import Erdos1162.PrimitiveTenDeletion
public import Erdos1162.FivePairTenDeletion
public import Erdos1162.TenAffineFiveKernel
public import Erdos1162.FiveScalarConjugation
public import Erdos1162.TenSixWeightedComparison
import all Erdos1162.TenAffineFiveDeletion
import all Erdos1162.CyclicOrbitDeletion
import all Erdos1162.FiveActionDeletion
import Mathlib.Tactic.NormNum

/-!
# Forward bounds for transitive ten-point orbits

Combining the primitive case, minimal blocks of two points and two blocks of five points,
`transitive_ten_even_polynomial` gives the even polynomial forward bound for subgroups with a
transitive ten-point orbit, and `transitive_ten_odd_polynomial` gives the odd one when the even
remainder has polynomial forward bounds. `ActualTwoBlockWreathChart.mapComponent` transports a
two-block chart along an isomorphism of its component.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

/-- Changing the faithful labels of the component preserves the exact
chart, including the top and every component realization. -/
def ActualTwoBlockWreathChart.mapComponent {U D R : Type}
    [Group U] [Group D] [Group R] (B : ActualTwoBlockWreathChart U D) (e : D ≃* R) :
    ActualTwoBlockWreathChart U R where
  hom := (WreathProduct.map e.toMonoidHom).comp B.hom
  injective := (WreathProduct.map_injective e.injective).comp B.injective
  top_surjective := B.top_surjective
  full_component i r := by
    obtain ⟨a,ha⟩ := B.full_component i (e.symm r)
    exact ⟨⟨a.val,a.property⟩,(congrArg e ha).trans (e.apply_symm_apply r)⟩

private theorem fixed_five_pair_ten_polynomials (U : Subgroup (Perm (Fin 10)))
    (h : HasOriginalTenPairBlock U) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  have h' : HasOriginalFivePairTenModel U := h
  exact ⟨five_pair_ten_even_polynomial.mono (fun _ _ _ h => ⟨U,h',h⟩),
    fun heven => (five_pair_ten_odd_polynomial heven).mono (fun _ _ _ h => ⟨U,h',h⟩)⟩

private theorem fixed_two_five_affine_ten_polynomials (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  classical
  rcases ten_affine_translation_kernel_card_or_pair U R B P hP with hpair | h25
  · exact fixed_five_pair_ten_polynomials U hpair
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e,ψ,hψ,hconj⟩ := five_cycle_scalar_chart R P hP
  let j : ψ.ker ≃* P := MulEquiv.subgroupCongr hψ
  let e' := j.trans e
  have hτ (r : R) (k : ψ.ker) : (e' (MulAut.conjNormal r k)).toAdd =
      affineFiveScalarRepresentation (ψ r) (e' k).toAdd := by
    have hc : j (MulAut.conjNormal r k) = MulAut.conjNormal r (j k) := Subtype.ext rfl
    change (e (j (MulAut.conjNormal r k))).toAdd = _
    rw [hc]
    exact hconj r (j k)
  let K := ((WreathProduct.map ψ).comp B.hom).ker
  have hK : K = B.translationKernel P := by
    ext u
    change u ∈ ((WreathProduct.map ψ).comp B.hom).ker ↔
      u ∈ ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker
    rw [mem_ker_map_comp,mem_ker_map_comp,hψ,QuotientGroup.ker_mk']
  let φ := QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom)
  let ρ := wreathCoordinateRepresentation φ affineFiveScalarRepresentation
  by_cases hirr : ∀ M : Subrepresentation ρ, M.toSubmodule = ⊥ ∨ M.toSubmodule = ⊤
  · have hmin (L : Subgroup U) (hLn : L.Normal) (hL : L ≤ B.translationKernel P) :
        L = ⊥ ∨ L = B.translationKernel P := by
      let := hLn
      rw [← hK] at hL ⊢
      exact two_block_translation_minimal_of_scalar_irreducible R B ψ e' hτ hirr L hL
    obtain ⟨hev,hod⟩ := ten_affine_full_irreducible_polynomial U R B P hP h25 hmin
    exact ⟨hev,fun _ => hod⟩
  · push Not at hirr
    obtain ⟨M,hm,hM⟩ := hirr
    have hTop (i j : Fin 2) : ∃ q : U ⧸ K, (φ q).right • i = j := by
      obtain ⟨u,hu⟩ := B.top_surjective (Equiv.swap i j)
      refine ⟨QuotientGroup.mk' K u,?_⟩
      change (B.hom u).right i = j
      change (B.hom u).right = Equiv.swap i j at hu
      rw [hu,Equiv.swap_apply_left]
    obtain ⟨f,hf⟩ := two_five_affine_scalar_comparator_of_reducible φ
      (QuotientGroup.kerLift_injective _) hTop (Nat.card_fin 2) M hm hM
    obtain ⟨D,hD⟩ := two_block_affine_character_comparison R B ψ e' hτ
    obtain ⟨C,hC,hrow⟩ := ten_six_weighted_comparison_forward_row U f.range D (fun b J => by
      have h := hD b J
      rwa [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h)
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average (c := 1/256) hC (by norm_num)
      (hrow.mono fun _ h _ => h),
      fun _ => ten_odd_polynomial_of_exponential_average (c := 1/256) hC (by norm_num) hrow⟩

private theorem fixed_two_five_ten_polynomials (U : Subgroup (Perm (Fin 10)))
    (h : HasOriginalTenFiveBlock U) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  obtain ⟨hU,x,D,hD,hF,hT⟩ := h
  let := hU
  rcases original_ten_five_block_comparator_or_normal_cycle U hD hF with hc | ⟨P,hPn,hP⟩
  · obtain ⟨he,ho⟩ := ten_two_label_comparator_polynomial U hc
    exact ⟨he,fun _ => ho⟩
  · let := hPn
    let eF := Finite.equivFinOfCardEq hF
    let L := inducedGroup (stabilizer U D) D
    let R := numberedGroup L eF
    let e : L ≃* R := numberedGroupEquiv L eF
    let B := (hD.actualTwoBlockWreathChart hT).mapComponent e
    let P' := P.map e.toMonoidHom
    let : P'.Normal := hPn.map e.toMonoidHom e.surjective
    have hP' : Nat.card P' = 5 := (Subgroup.card_map_of_injective e.injective).trans hP
    exact fixed_two_five_affine_ten_polynomials U R B P' hP'

private theorem fixed_transitive_ten_polynomials (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  rcases transitive_ten_actual_block_partition U with hp | hpair | hfive
  · exact ⟨fixed_primitive_ten_even_polynomial U hp, fun heven => fixed_primitive_ten_odd_polynomial heven U hp⟩
  · exact fixed_five_pair_ten_polynomials U hpair
  · exact fixed_two_five_ten_polynomials U hfive

/-- Every actual ten-point transitive orbit has an even forward row. -/
theorem transitive_ten_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 10 H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // IsPretransitive U (Fin 10)}
  apply (even_family_polynomial_exists_finite
    (fun t : T => fun _ H => ∃ u, InducesLocalAction H u t.val)
    (fun t => by
      let := t.property
      exact (fixed_transitive_ten_polynomials t.val).1)).mono
  rintro _ _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

/-- Every actual ten-point transitive orbit has an odd forward row under
the existing even remainder. -/
theorem transitive_ten_odd_polynomial (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 10 H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // IsPretransitive U (Fin 10)}
  apply (odd_family_polynomial_exists_finite
    (fun t : T => fun _ H => ∃ u, InducesLocalAction H u t.val)
    (fun t => by
      let := t.property
      exact (fixed_transitive_ten_polynomials t.val).2 heven)).mono
  rintro _ _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.transitive_ten_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_ten_even_polynomial

/-- info: 'Erdos1162.transitive_ten_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_ten_odd_polynomial
