module

public import Erdos1162.RepeatedTripleForward
public import Erdos1162.EvenNativeFrontierPredicates
public import Erdos1162.EvenRemainderAtFive

/-!
# Repeated triple packets in marker profiles

`FitsNativeMarkerProfile.hasBinarySignTriplePacketInDegree` puts all three-point orbits of a native
marker profile into one packet whose joint image on the exterior and the triple signs is a
`2`-group. Marker profiles with between two and a fixed upper bound of triple orbits, and positive
marker defects with boundedly many triples, satisfy even polynomial forward bounds.
`even_noncanonical_polynomial_of_large_marker_frontier` deduces
`EvenRemainderHasPolynomialForwardBounds` from such bounds for the noncritical binary family,
positive marker defects with at least `T` triples and the outside frontier.
-/

@[expose] public section

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem exists_triple_orbit_support {n t : ℕ} (H : Subgroup (Perm (Fin n)))
    (ht : actualOrbitCount H 3 = t) :
    ∃ (u : Fin (3*t) ↪ Fin n) (o : Fin t → orbitRel.Quotient H (Fin n))
      (e : ∀ i, Fin 3 ≃ (o i).orbit),
      (∀ i x, u (equalBlockLabel 3 t ⟨i, x⟩) = (e i x).val) ∧
      (∀ x : Fin n, x ∈ Set.range u ↔
        Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' x : orbitRel.Quotient H (Fin n))) = 3) := by
  classical
  let I := orbitRel.Quotient H (Fin n)
  let T := {o : I // Nat.card o.orbit = 3}
  let a : Fin t ≃ T := (Finite.equivFinOfCardEq (show Nat.card T = t from ht)).symm
  let e (i : Fin t) : Fin 3 ≃ (a i).val.orbit :=
    (Finite.equivFinOfCardEq (a i).property).symm
  let label (p : Σ _ : Fin t, Fin 3) : Fin n := (e p.1 p.2).val
  have hlabel (i : Fin t) (x : Fin 3) : (Quotient.mk'' (label ⟨i, x⟩) : I) = (a i).val :=
    orbitRel.Quotient.mem_orbit.mp (e i x).property
  have hinj : Function.Injective label := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := a.injective (Subtype.ext ((hlabel i x).symm.trans
      ((congrArg (fun z : Fin n => (Quotient.mk'' z : I)) h).trans (hlabel j y))))
    subst j
    have hxy : x = y := (e i).injective (Subtype.ext h)
    cases hxy
    rfl
  let u := (equalBlockLabel 3 t).symm.toEmbedding.trans ⟨label, hinj⟩
  have hu (i : Fin t) (x : Fin 3) : u (equalBlockLabel 3 t ⟨i, x⟩) = label ⟨i, x⟩ := by
    change label ((equalBlockLabel 3 t).symm (equalBlockLabel 3 t ⟨i, x⟩)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨u, fun i => (a i).val, e, hu, ?_⟩
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := (equalBlockLabel 3 t).surjective y
    rw [hu, hlabel]
    exact (a i).property
  · intro hx
    let c : T := ⟨Quotient.mk'' x, hx⟩
    obtain ⟨i, hi⟩ := a.surjective c
    have hx' : x ∈ (a i).val.orbit :=
      orbitRel.Quotient.mem_orbit.mpr (congrArg Subtype.val hi).symm
    obtain ⟨j, hj⟩ := (e i).surjective ⟨x, hx'⟩
    refine ⟨equalBlockLabel 3 t ⟨i, j⟩, ?_⟩
    rw [hu]
    exact congrArg Subtype.val hj

private theorem sign_coordinate_square_eq_one (v : Multiplicative (Fin 1 → ZMod 2)) :
    v^2 = 1 := by
  rw [pow_two]
  apply Multiplicative.toAdd.injective
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (v.toAdd i)

private theorem hasBinarySignTriplePacket_of_support {b t : ℕ}
    (H : Subgroup (Perm (Fin (b+3*t)))) (hfit : FitsNativeMarkerProfile H)
    (u : Fin (3*t) ↪ Fin (b+3*t)) (o : Fin t → orbitRel.Quotient H (Fin (b+3*t)))
    (e : ∀ i, Fin 3 ≃ (o i).orbit)
    (hu : ∀ i x, u (equalBlockLabel 3 t ⟨i, x⟩) = (e i x).val)
    (hrange : ∀ x : Fin (b+3*t), x ∈ Set.range u ↔
      Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' x : orbitRel.Quotient H (Fin (b+3*t)))) = 3) :
    HasBinarySignTriplePacket b t H := by
  classical
  let L := (symmetricPacket 3 t).range
  have hexterior (s : SymmetricTripleProduct b t) (j : Fin b) :
      placeSymmetricTriples u s (supportChart u (.inr j)) = supportChart u (.inr (s.1 j)) :=
    supportAction_apply_exterior u L (s.1, ⟨symmetricPacket 3 t s.2, ⟨s.2, rfl⟩⟩) j
  have hrestrict (g : H) : ∃ s : SymmetricTripleProduct b t, placeSymmetricTriples u s = g.val := by
    let p (i : Fin t) := MulAction.toPermHom H (o i).orbit g
    let a (i : Fin t) : symmetricBlock 3 := ⟨(e i).symm.permCongrHom (p i), Subgroup.mem_top _⟩
    let aL : L := ⟨symmetricPacket 3 t a, ⟨a, rfl⟩⟩
    have hlocal (j : Fin (3*t)) : g.val (u j) = u (aL.val j) := by
      obtain ⟨⟨i, x⟩, rfl⟩ := (equalBlockLabel 3 t).surjective j
      have hpoint : aL.val (equalBlockLabel 3 t ⟨i, x⟩) =
          equalBlockLabel 3 t ⟨i, (a i).val x⟩ :=
        labelledPermHom_apply_block (equalBlockLabel 3 t) _ i x
      rw [hpoint, hu, hu]
      change (p i (e i x)).val = (e i ((e i).symm (p i (e i x)))).val
      rw [(e i).apply_symm_apply]
    obtain ⟨k, hk⟩ := exists_supportAction u L g.val aL hlocal
    exact ⟨(k, a), hk⟩
  let S := H.comap (placeSymmetricTriples u)
  refine ⟨u, S, ?_, ?_⟩
  · rintro ⟨_, s, hs, rfl⟩
    let g : H := ⟨placeSymmetricTriples u s, hs⟩
    let E := {c : orbitRel.Quotient H (Fin (b+3*t)) // Nat.card c.orbit ≠ 3}
    let : Fintype E := Fintype.ofFinite _
    have hbinary (c : E) : IsPGroup 2 (transitiveConstituent H c.val) :=
      (hfit c.val).resolve_right (fun h => c.property h.1)
    choose k hk using fun c : E => hbinary c (toTransitiveConstituent H c.val g)
    let K := (∑ c : E, k c) + 1
    refine ⟨K, Subtype.ext ?_⟩
    apply Prod.ext
    · change s.1^(2^K) = 1
      apply Equiv.ext
      intro j
      let x := supportChart u (.inr j)
      have hx : x ∉ Set.range u := by
        rintro ⟨i, hi⟩
        exact nomatch ((supportChart u).injective ((supportChart_inl u i).trans hi))
      let c : E := ⟨Quotient.mk'' x, fun hc => hx ((hrange x).mpr hc)⟩
      let y : c.val.orbit := ⟨x, orbitRel.Quotient.mem_orbit.mpr rfl⟩
      have hle : k c ≤ K := (Finset.single_le_sum (fun i _ => Nat.zero_le (k i))
        (Finset.mem_univ c)).trans (Nat.le_succ _)
      have hpower : toTransitiveConstituent H c.val g ^ (2^K) = 1 := by
        have hK : K = k c + (K-k c) := (Nat.add_sub_of_le hle).symm
        rw [hK, pow_add, pow_mul, hk c, one_pow]
      have hfix : (g.val^(2^K)) x = x := by
        have hh := (map_pow (toTransitiveConstituent H c.val) g (2^K)).trans hpower
        have h := congrArg (fun z : transitiveConstituent H c.val => (z.val y).val) hh
        change (g^(2^K) : H).val x = x at h
        simpa only [Subgroup.coe_pow] using h
      have hplaced : (g.val^(2^K)) x = supportChart u (.inr ((s.1^(2^K)) j)) := by
        change (placeSymmetricTriples u s ^ (2^K)) _ = _
        rw [← map_pow]
        exact hexterior (s^(2^K)) j
      exact Sum.inr.inj ((supportChart u).injective (hplaced.symm.trans hfix))
    · funext i
      change (symmetricBlockSign 3 (s.2 i))^(2^K) = 1
      have hk' : (2:ℕ)^K = 2 * 2^(∑ c : E, k c) := pow_succ' _ _
      rw [hk', pow_mul, sign_coordinate_square_eq_one, one_pow]
  · ext g
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hg
      obtain ⟨s, hs⟩ := hrestrict ⟨g, hg⟩
      exact ⟨s, show placeSymmetricTriples u s ∈ H from hs.symm ▸ hg, hs⟩

/-- All actual three-point orbits of a marker profile form a packet with
binary signs on its original exterior. -/
theorem FitsNativeMarkerProfile.hasBinarySignTriplePacketInDegree {n t : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : FitsNativeMarkerProfile H)
    (ht : actualOrbitCount H 3 = t) :
    HasBinarySignTriplePacketInDegree t H := by
  obtain ⟨u, o, e, hu, hrange⟩ := exists_triple_orbit_support H ht
  have hn : 3*t ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective u u.injective
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨b, rfl, hasBinarySignTriplePacket_of_support H h u o e hu hrange⟩

/-- A marker profile with a fixed number of at least two actual triple orbits
has the polynomial forward estimate. -/
theorem fixed_marker_profile_polynomial {t : ℕ} (ht : 2 ≤ t) :
    EvenFamilyPolynomialForwardBound (fun _ H => FitsNativeMarkerProfile H ∧ actualOrbitCount H 3 = t) :=
  (binary_sign_triple_packet_polynomial t ht).mono (fun _ _ _ h =>
    h.1.hasBinarySignTriplePacketInDegree h.2)

/-- The same estimate holds for any bounded number of actual triple orbits. -/
theorem bounded_marker_profile_polynomial (T : ℕ) : EvenFamilyPolynomialForwardBound
    (fun _ H => FitsNativeMarkerProfile H ∧ 2 ≤ actualOrbitCount H 3 ∧ actualOrbitCount H 3 < T) := by
  induction T with
  | zero =>
    intro k
    refine ⟨0,le_rfl,Eventually.of_forall fun n _ => ?_⟩
    let : IsEmpty {H : Subgroup (Perm (Fin n)) // FitsNativeMarkerProfile H ∧
        2 ≤ actualOrbitCount H 3 ∧ actualOrbitCount H 3 < 0} :=
      ⟨fun H => Nat.not_lt_zero _ H.property.2.2⟩
    simp [subgroupFamilyRatio]
  | succ T ih =>
    by_cases hT : 2 ≤ T
    · apply (ih.union (fixed_marker_profile_polynomial hT)).mono
      intro _ _ H hH
      obtain ⟨hfit, hlo, hhi⟩ := hH
      by_cases h : actualOrbitCount H 3 < T
      · exact Or.inl ⟨hfit,hlo,h⟩
      · exact Or.inr ⟨hfit,by omega⟩
    · apply ih.mono
      intro _ _ H hH
      obtain ⟨hfit, hlo, hhi⟩ := hH
      exact False.elim (by omega)

/-- Fixed points already have their own row. With none present, a positive
marker defect includes at least two actual triples. -/
theorem bounded_positive_marker_defect_polynomial (T : ℕ) : EvenFamilyPolynomialForwardBound
    (fun _ H => HasNativePositiveMarkerDefect H ∧ actualOrbitCount H 3 < T) := by
  have hfixed : EvenFamilyPolynomialForwardBound (fun _ H => HasCommonFixedPoint H) :=
    even_common_fixed_point_polynomial
  apply (hfixed.union (bounded_marker_profile_polynomial T)).mono
  intro n _ H hH
  by_cases hf : HasCommonFixedPoint H
  · exact Or.inl hf
  have hzero : actualOrbitCount H 1 = 0 := by
    classical
    unfold actualOrbitCount
    let : IsEmpty {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1} := ⟨fun o => by
      have hcard : Nat.card (MulAction.orbit H o.val.out) = 1 := by
        rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
        exact o.property
      rw [Nat.card_eq_fintype_card] at hcard
      have hpoint := mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard
      exact hf ⟨o.val.out,fun g hg => mem_fixedPoints.mp hpoint ⟨g,hg⟩⟩⟩
    exact Nat.card_of_isEmpty
  have hdefect := hH.1.2
  exact Or.inr ⟨hH.1.1,by omega,hH.2⟩

/-- At each chosen threshold, only the positive marker family with at least
that many actual triple orbits still requires a normalized row. -/
theorem even_noncanonical_polynomial_of_large_marker_frontier (T : ℕ)
    (hbinary : EvenFamilyPolynomialForwardBound (fun _ H => IsNativeNoncriticalBinary H))
    (hmarker : EvenFamilyPolynomialForwardBound
      (fun _ H => HasNativePositiveMarkerDefect H ∧ T ≤ actualOrbitCount H 3))
    (houtside : EvenFamilyPolynomialForwardBound (OutsideNativeEvenFrontier 5)) :
    EvenRemainderHasPolynomialForwardBounds := by
  apply even_noncanonical_polynomial_of_outside_frontier hbinary _ houtside
  apply ((bounded_positive_marker_defect_polynomial T).union hmarker).mono
  intro _ _ H hH
  rcases lt_or_ge (actualOrbitCount H 3) T with h | h
  · exact Or.inl ⟨hH,h⟩
  · exact Or.inr ⟨hH,h⟩

end Erdos1162

/-- info: 'Erdos1162.bounded_marker_profile_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.bounded_marker_profile_polynomial

/-- info: 'Erdos1162.even_noncanonical_polynomial_of_large_marker_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_noncanonical_polynomial_of_large_marker_frontier
