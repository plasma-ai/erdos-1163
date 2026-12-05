module

public import Erdos1162.BoundedQuartetResidualRecognition
public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.EvenTwoLabelComparator
public import Erdos1162.FiveActionDeletion
public import Erdos1162.NativePacketRecognition
public import Erdos1162.NaturalSymmetricFourEven
public import Erdos1162.SevenActionDeletion
public import Erdos1162.ShortLocalAxisEvenRow
public import Erdos1162.SmallPacketOrbitCoverage
public import Erdos1162.SplitPrimeActionDeletion
public import Erdos1162.TransitiveSixEvenRecurrence
import all Erdos1162.CyclicOrbitDeletion
import Mathlib.Tactic.Positivity

/-!
# Marked nonbinary orbits outside the even native frontier

With orbit cutoff `W`, `outside_native_even_frontier_has_marked_orbit` gives each subgroup in
`OutsideNativeEvenFrontier 5` a natural symmetric four-point action or a transitive orbit of width
`5 ≤ w < W` whose image is neither a `2`-group nor an overgroup of `A_w`. Under further local
exclusions, `outside_native_even_frontier_bounded_partition` reduces the latter alternative to
widths five through eleven or a quartet orbit. Assuming the coarse count, the residual rows at
widths eight through ten and the quartet exclusions,
`bounded_outside_even_frontier_of_small_rows_and_quartet_exclusions` gives the even polynomial
forward bound.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- The marked transitive local action has a nonbinary image and misses the
natural alternating and symmetric actions on its labels. -/
def HasNonbinaryNonalternatingOrbit {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n),
    IsPretransitive U (Fin w) ∧ InducesLocalAction H u U ∧
      ¬ IsPGroup 2 U ∧ ¬ alternatingGroup (Fin w) ≤ U

private theorem label_nonbinary_orbit {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (x : Fin n) (hn : ¬ IsPGroup 2 (MulAction.toPermHom H (orbit H x)).range) :
    ∃ (U : Subgroup (Perm (Fin (Nat.card (orbit H x)))))
      (u : Fin (Nat.card (orbit H x)) ↪ Fin n),
      IsPretransitive U (Fin (Nat.card (orbit H x))) ∧ InducesLocalAction H u U ∧ ¬ IsPGroup 2 U := by
  let e := Finite.equivFin (orbit H x)
  let ρ := MulAction.toPermHom H (orbit H x)
  let V := numberedGroup H e
  let f : ρ.range →* V := (e.permCongrHom.toMonoidHom.comp ρ.range.subtype).codRestrict _ (fun z => by
    obtain ⟨g,hg⟩ := z.property
    exact ⟨g,congrArg e.permCongrHom hg⟩)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (e.permCongrHom.injective (congrArg Subtype.val h))
  exact ⟨V,_,inferInstance,
    induced_labelled_actual_orbit H x e,fun h => hn (h.of_injective f hf)⟩

private theorem marked_nonbinary_orbit_of_factor {n W : ℕ} (H : Subgroup (Perm (Fin n)))
    (hW : HasOrbitCutoff W H) (halt : ¬ HasNativeNaturalAlternatingOrbit 5 n H)
    (o : orbitRel.Quotient H (Fin n)) (h5 : 5 ≤ Nat.card o.orbit)
    (hn : ¬ IsPGroup 2 (transitiveConstituent H o)) :
    ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H := by
  revert o
  refine Quotient.ind fun x => ?_
  intro h5 hn
  obtain ⟨U,u,ht,hu,hU⟩ := label_nonbinary_orbit H x hn
  let w := Nat.card (orbit H x)
  have hwn : w ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : orbit H x → Fin n) Subtype.val_injective
  refine ⟨w,h5,hW x,U,u,ht,hu,hU,?_⟩
  intro hAlt
  exact halt ⟨w,Finset.mem_Icc.mpr ⟨h5,hwn⟩,U,hAlt,u,hu⟩

/-- A subgroup outside the marker, mixed-packet and natural alternating
families has a marked nonbinary orbit. Below five points, its only possible
uncovered action is the full symmetric action on four points. -/
theorem native_outside_profile_has_marked_orbit {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hW : HasOrbitCutoff W H) (hmarker : ¬ FitsNativeMarkerProfile H)
    (hpacket : ¬ HasNativeMixedPacketOrbits H) (halt : ¬ HasNativeNaturalAlternatingOrbit 5 n H) :
    HasNaturalSymmetricFourAction H ∨
      ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H := by
  classical
  have hcover : ¬ NativePacketRecognition.Covered H := fun h =>
    (NativePacketRecognition.fits_or_hasMixedPacketOrbits H h).elim hmarker hpacket
  obtain ⟨o,ho⟩ := not_forall.mp hcover
  by_cases hs : Nat.card o.orbit ≤ 4
  · left
    rcases small_orbit_factor_classification H o hs with hb | hm | hc | ha | hS
    · exact (ho (Or.inl hb)).elim
    · exact (ho (Or.inr (Or.inl hm))).elim
    · exact (ho (Or.inr (Or.inr (Or.inl hc)))).elim
    · exact (ho (Or.inr (Or.inr (Or.inr ha)))).elim
    · obtain ⟨u,_,hu⟩ := hS
      exact ⟨u,hu⟩
  · exact Or.inr (marked_nonbinary_orbit_of_factor H hW halt o (by omega) (fun h => ho (Or.inl h)))

/-- The even outside frontier has an actual marked nonbinary orbit. -/
theorem outside_native_even_frontier_has_marked_orbit {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hW : HasOrbitCutoff W H) (houtside : OutsideNativeEvenFrontier 5 n H) :
    HasNaturalSymmetricFourAction H ∨
      ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H := by
  obtain ⟨_,_,hmarker,_,hpacket,halt⟩ := houtside
  exact native_outside_profile_has_marked_orbit hW hmarker hpacket halt

/-- After the checked nonabelian rows and the stated local exclusions,
the bounded exterior reduces to symmetric four-point actions, widths five
through eleven, or one of the literal quartet rows. -/
theorem outside_native_even_frontier_bounded_partition {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hW : HasOrbitCutoff W H) (houtside : OutsideNativeEvenFrontier 5 n H)
    (hstrict : ¬ HasBoundedSemisimpleCoverAction W H)
    (hprim : ¬ HasBoundedNonabelianPrimitiveAction W H)
    (hblock : ¬ HasBoundedNonabelianMinimalBlockAction W H)
    (hex : ∀ {w : ℕ} (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n)
      (ht : IsPretransitive U (Fin w)),
      letI := ht
      12 ≤ w → w < W → InducesLocalAction H u U → ¬ IsPGroup 2 U →
        ¬ alternatingGroup (Fin w) ≤ U → QuartetResidualLocalExclusions U) :
    HasNaturalSymmetricFourAction H ∨
      (∃ w ∈ Finset.Icc 5 11, HasNonbinaryNonalternatingOrbit w H) ∨
        HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  rcases outside_native_even_frontier_has_marked_orbit hW houtside with hS | ⟨w,h5,hw,hU⟩
  · exact Or.inl hS
  · apply Or.inr
    by_cases hsmall : w ≤ 11
    · exact Or.inl ⟨w,Finset.mem_Icc.mpr ⟨h5,hsmall⟩,hU⟩
    · apply Or.inr
      obtain ⟨U,u,ht,hu,hn,ha⟩ := hU
      let := ht
      have h12 : 12 ≤ w := by omega
      exact has_residual_quartet_orbit_of_marked_action u hu hW h12 hstrict hprim hblock
        (hex U u ht h12 hw hu hn ha)

private theorem even_bound_of_all_parities
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P n) ≤ K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
        ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    EvenFamilyPolynomialForwardBound P := by
  obtain ⟨K,hK,hrow⟩ := h
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num)
    (hrow.mono fun _ h _ => h)

/-- The bounded outside family follows from the residual marked rows at widths
eight through ten and the local quartet exclusions. -/
theorem bounded_outside_even_frontier_of_small_rows_and_quartet_exclusions (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2))
    (hsmall : EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧
      (∃ w ∈ Finset.Icc 8 10, HasNonbinaryNonalternatingOrbit w H) ∧
      ¬ HasShortAxisEight H ∧ ¬ HasBoundedTwoLabelComparator W H))
    (hex : ∀ (n : ℕ) (H : Subgroup (Perm (Fin n))), HasOrbitCutoff W H → OutsideNativeEvenFrontier 5 n H →
      ¬ HasBoundedSemisimpleCoverAction W H → ¬ HasBoundedNonabelianPrimitiveAction W H →
      ¬ HasBoundedNonabelianMinimalBlockAction W H → ¬ HasNaturalSymmetricFourAction H →
      ¬ (∃ w ∈ Finset.Icc 5 11, HasNonbinaryNonalternatingOrbit w H) →
      ∀ {w : ℕ} (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n) (ht : IsPretransitive U (Fin w)),
        letI := ht
        12 ≤ w → w < W → InducesLocalAction H u U → ¬ IsPGroup 2 U →
          ¬ alternatingGroup (Fin w) ≤ U → QuartetResidualLocalExclusions U) :
    EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ OutsideNativeEvenFrontier 5 n H) := by
  have hstrict := even_bound_of_all_parities (bounded_semisimple_cover_forward_row W hcoarse)
  have hblock := even_bound_of_all_parities (bounded_nonabelian_minimal_block_forward_row W hcoarse)
  have hquartet := even_bound_of_all_parities (residual_quartet_recurrence hcoarse)
  have hS4 := evenPolynomialBound_orbitCutoff_naturalSymmetricFour W
  let T := ↥({5,6,7,11} : Finset ℕ)
  let P (w : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := HasTransitiveOrbit w.val H
  have hknown (w : T) : EvenFamilyPolynomialForwardBound (P w) := by
    have hm := w.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · simpa only [P,h] using transitive_five_even_polynomial hcoarse
    · simpa only [P,h] using transitive_six_even_polynomial
    · simpa only [P,h] using even_bound_of_all_parities (transitive_seven_forward_row hcoarse)
    · simpa only [P,h] using even_bound_of_all_parities (transitive_eleven_forward_row hcoarse)
  have hsmallCount : EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧
      ∃ w ∈ Finset.Icc 8 10, HasNonbinaryNonalternatingOrbit w H) := by
    apply ((degree_eight_short_axis_even_polynomial.union
      (even_bounded_two_label_comparator_polynomial W)).union hsmall).mono
    intro n _ H hH
    by_cases hs : HasShortAxisEight H
    · exact Or.inl (Or.inl hs)
    by_cases hc : HasBoundedTwoLabelComparator W H
    · exact Or.inl (Or.inr hc)
    · exact Or.inr ⟨hH.1,hH.2,hs,hc⟩
  have hsmallAll : EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧
      ∃ w ∈ Finset.Icc 5 11, HasNonbinaryNonalternatingOrbit w H) := by
    apply ((even_family_polynomial_exists_finite P hknown).union hsmallCount).mono
    rintro n _ H ⟨hW,w,hw,hU⟩
    by_cases hs : w ∈ Finset.Icc 8 10
    · exact Or.inr ⟨hW,w,hs,hU⟩
    · have hmenu : w ∈ ({5,6,7,11} : Finset ℕ) := by
        simp only [Finset.mem_Icc] at hw hs
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      obtain ⟨U,u,ht,hu,_,_⟩ := hU
      exact Or.inl ⟨⟨w,hmenu⟩,U,ht,u,hu⟩
  have hprim : EvenFamilyPolynomialForwardBound (fun _ H => HasBoundedNonabelianPrimitiveAction W H) := by
    intro k
    obtain ⟨K,hK,hrow⟩ := bounded_nonabelian_primitive_even_forward_row W k
    refine ⟨K,hK,hrow.mono fun n hn he => (hn he).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold evenForwardSum
    rw [Finset.sum_range_succ]
    linarith [familyRatio_nonneg n (fun _ => True)]
  apply (hstrict.union (hprim.union (hblock.union (hS4.union (hsmallAll.union hquartet))))).mono
  intro n _ H hH
  obtain ⟨hW,houtside⟩ := hH
  by_cases hstrict' : HasBoundedSemisimpleCoverAction W H
  · exact Or.inl hstrict'
  apply Or.inr
  by_cases hprim' : HasBoundedNonabelianPrimitiveAction W H
  · exact Or.inl hprim'
  apply Or.inr
  by_cases hblock' : HasBoundedNonabelianMinimalBlockAction W H
  · exact Or.inl hblock'
  apply Or.inr
  by_cases hS : HasNaturalSymmetricFourAction H
  · exact Or.inl ⟨hW,hS⟩
  apply Or.inr
  by_cases hsm : ∃ w ∈ Finset.Icc 5 11, HasNonbinaryNonalternatingOrbit w H
  · exact Or.inl ⟨hW,hsm⟩
  apply Or.inr
  exact ((outside_native_even_frontier_bounded_partition hW houtside hstrict' hprim' hblock'
    (hex n H hW houtside hstrict' hprim' hblock' hS hsm)).resolve_left hS).resolve_left hsm

/-- info: 'Erdos1162.outside_native_even_frontier_bounded_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_native_even_frontier_bounded_partition

/-- info: 'Erdos1162.bounded_outside_even_frontier_of_small_rows_and_quartet_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_outside_even_frontier_of_small_rows_and_quartet_exclusions

end Erdos1162
