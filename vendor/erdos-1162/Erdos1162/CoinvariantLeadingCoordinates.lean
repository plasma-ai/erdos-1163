module

public import Erdos1162.LeadingCoordinates
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RingTheory.Noetherian.Orzech

/-! Coinvariants with unrelated leading coordinates.

Let a representation act on a space with injective coordinates, and let a
relation on the positions have the raising property: whenever `x` has leading
coordinate `a` and `a` is related to `c`, some group element moves `x` to a
vector with leading coordinate `c`. Then the coinvariants have a basis whose
lifts have pairwise unrelated leading coordinates. Among the lifts of bases, one
with the least sum of leading coordinates has this property: a related pair
would let one lift cancel the leading entry of another, lowering the sum. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

variable {ι k V W : Type*} [LinearOrder ι] [Fintype ι] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- If a surjection `q` lets leading coordinates be raised along `R` without
changing images, then `W` has a basis whose lifts under `q` have pairwise
unrelated leading coordinates. -/
private theorem exists_basis_pairwise_not_rel [FiniteDimensional k W]
    {C : V →ₗ[k] ι → k} (hC : Function.Injective C) {q : V →ₗ[k] W}
    (hq : Function.Surjective q) {R : ι → ι → Prop}
    (hR : ∀ (x : V) (a c : ι), IsLeadingCoordinate C x a → R a c →
      ∃ y, q y = q x ∧ IsLeadingCoordinate C y c) :
    ∃ (b : Module.Basis (Fin (Module.finrank k W)) k W) (w : Fin (Module.finrank k W) → V)
      (a : Fin (Module.finrank k W) → ι),
      (∀ i, b i = q (w i)) ∧ (∀ i, IsLeadingCoordinate C (w i) (a i)) ∧
        Pairwise fun i j => ¬ R (a i) (a j) := by
  classical
  -- The number of positions before `a`, a strictly monotone height on positions.
  let r : ι → ℕ := fun a => (Finset.univ.filter (· < a)).card
  have hr {a c : ι} (h : c < a) : r c < r a := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨c, by simpa using h, by simp⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans h
  -- Lifts of spanning families, with their leading coordinates and height sum.
  let P : ℕ → Prop := fun N => ∃ (w : Fin (Module.finrank k W) → V)
    (a : Fin (Module.finrank k W) → ι), ⊤ ≤ Submodule.span k (Set.range (q ∘ w)) ∧
      (∀ i, IsLeadingCoordinate C (w i) (a i)) ∧ ∑ i, r (a i) = N
  have hP : ∃ N, P N := by
    let b₀ := Module.finBasis k W
    choose w hw using fun i => hq (b₀ i)
    have hCw (i : Fin (Module.finrank k W)) : C (w i) ≠ 0 := by
      intro h
      apply b₀.ne_zero i
      rw [← hw i, hC (h.trans (map_zero C).symm), map_zero]
    choose a ha using fun i => exists_isLeadingPosition (hCw i)
    refine ⟨_, w, a, ?_, ha, rfl⟩
    have hrange : Set.range (q ∘ w) = Set.range b₀ := congrArg Set.range (funext hw)
    rw [hrange, b₀.span_eq]
  obtain ⟨w, a, hspan, hlead, hsum⟩ := Nat.find_spec hP
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (q ∘ w) hspan (Fintype.card_fin _), w, a,
    fun i => by simp, hlead, ?_⟩
  intro i j hij hrel
  -- Raise `w i` to the leading coordinate of `w j` and cancel that entry of `w j`.
  obtain ⟨y, hyq, hy⟩ := hR (w i) (a i) (a j) (hlead i) hrel
  obtain ⟨z, hz⟩ : ∃ z, z = w j - (C (w j) (a j) / C y (a j)) • y := ⟨_, rfl⟩
  obtain ⟨w', hw'j, hw'l⟩ : ∃ w' : Fin (Module.finrank k W) → V,
      w' j = z ∧ ∀ l, l ≠ j → w' l = w l :=
    ⟨Function.update w j z, Function.update_self _ _ _,
      fun l hl => Function.update_of_ne hl _ _⟩
  have hspan' : ⊤ ≤ Submodule.span k (Set.range (q ∘ w')) := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = j
    · rw [hl]
      have hqj : (q ∘ w) j = (q ∘ w') j + (C (w j) (a j) / C y (a j)) • (q ∘ w') i := by
        simp only [Function.comp_apply, hw'j, hw'l i hij, hz, map_sub, map_smul, hyq,
          sub_add_cancel]
      rw [hqj]
      exact add_mem (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · rw [Function.comp_apply, ← hw'l l hl]
      exact Submodule.subset_span ⟨l, rfl⟩
  -- The new family still spans, so its members are nonzero.
  have hz0 : z ≠ 0 := by
    have h := (linearIndependent_of_top_le_span_of_card_eq_finrank hspan'
      (Fintype.card_fin _)).ne_zero j
    rw [Function.comp_apply, hw'j] at h
    exact fun hz0 => h (by rw [hz0, map_zero])
  obtain ⟨c, hca, hc⟩ :=
    hy.exists_lt_isLeadingCoordinate_sub_smul hC (hlead j) (hz ▸ hz0)
  obtain ⟨a', ha'j, ha'l⟩ : ∃ a' : Fin (Module.finrank k W) → ι,
      a' j = c ∧ ∀ l, l ≠ j → a' l = a l :=
    ⟨Function.update a j c, Function.update_self _ _ _,
      fun l hl => Function.update_of_ne hl _ _⟩
  have hlead' (l : Fin (Module.finrank k W)) : IsLeadingCoordinate C (w' l) (a' l) := by
    by_cases hl : l = j
    · rw [hl, hw'j, ha'j, hz]
      exact hc
    · rw [hw'l l hl, ha'l l hl]
      exact hlead l
  have hlt : ∑ l, r (a' l) < ∑ l, r (a l) := by
    apply Finset.sum_lt_sum
    · intro l _
      by_cases hl : l = j
      · rw [hl, ha'j]
        exact (hr hca).le
      · rw [ha'l l hl]
    · exact ⟨j, Finset.mem_univ j, by rw [ha'j]; exact hr hca⟩
  rw [hsum] at hlt
  exact Nat.find_min hP hlt ⟨w', a', hspan', hlead', rfl⟩

variable {G : Type*} [Monoid G]

/-- **Coinvariants with unrelated leading coordinates.** Let `ρ` act on a space
with injective coordinates `C`, and let `R` be a relation on positions such that
whenever `x` has leading coordinate `a` and `R a c`, some `ρ g x` has leading
coordinate `c`. Then the coinvariants have a basis `b` lifting to vectors `w i`
with leading coordinates `a i`, such that `R (a i) (a j)` fails for all `i ≠ j`. -/
theorem exists_coinvariants_basis_isLeadingCoordinate (ρ : Representation k G V)
    {C : V →ₗ[k] ι → k} (hC : Function.Injective C) {R : ι → ι → Prop}
    (hR : ∀ (x : V) (a c : ι), IsLeadingCoordinate C x a → R a c →
      ∃ g : G, IsLeadingCoordinate C (ρ g x) c) :
    ∃ (b : Module.Basis (Fin (Module.finrank k ρ.Coinvariants)) k ρ.Coinvariants)
      (w : Fin (Module.finrank k ρ.Coinvariants) → V)
      (a : Fin (Module.finrank k ρ.Coinvariants) → ι),
      (∀ i, b i = Representation.Coinvariants.mk ρ (w i)) ∧
        (∀ i, IsLeadingCoordinate C (w i) (a i)) ∧ Pairwise fun i j => ¬ R (a i) (a j) := by
  have : FiniteDimensional k V := FiniteDimensional.of_injective C hC
  refine exists_basis_pairwise_not_rel hC (Representation.Coinvariants.mk_surjective ρ) ?_
  intro x a c hx hac
  obtain ⟨g, hg⟩ := hR x a c hx hac
  exact ⟨ρ g x, Representation.Coinvariants.mk_self_apply ρ g x, hg⟩

/-- **Coinvariants with unrelated leading coordinates, reflexive case.** If
moreover `R` is reflexive, the leading coordinates `a i` of the lifts are
distinct and form an antichain for `R`: a set of `finrank` positions no two
distinct elements of which are related by `R`. -/
theorem exists_coinvariants_basis_isLeadingCoordinate_of_refl (ρ : Representation k G V)
    {C : V →ₗ[k] ι → k} (hC : Function.Injective C) {R : ι → ι → Prop}
    (hRefl : ∀ a, R a a)
    (hR : ∀ (x : V) (a c : ι), IsLeadingCoordinate C x a → R a c →
      ∃ g : G, IsLeadingCoordinate C (ρ g x) c) :
    ∃ (b : Module.Basis (Fin (Module.finrank k ρ.Coinvariants)) k ρ.Coinvariants)
      (w : Fin (Module.finrank k ρ.Coinvariants) → V)
      (a : Fin (Module.finrank k ρ.Coinvariants) → ι),
      (∀ i, b i = Representation.Coinvariants.mk ρ (w i)) ∧
        (∀ i, IsLeadingCoordinate C (w i) (a i)) ∧ Function.Injective a ∧
          IsAntichain R (Set.range a) := by
  obtain ⟨b, w, a, hb, hlead, hpair⟩ := exists_coinvariants_basis_isLeadingCoordinate ρ hC hR
  refine ⟨b, w, a, hb, hlead, fun i j h => Classical.byContradiction fun hij => ?_, ?_⟩
  · exact @hpair i j hij (by rw [← h]; exact hRefl (a i))
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact @hpair i j fun hij => hne (congrArg a hij)

end Erdos1162
