module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Constituents and multiplicities of isotypic components

Defines `isotypicMultiplicity` as the module length of an isotypic component converted to a natural
number. In a finite semisimple module each component is isomorphic to `S^m` for any simple submodule
`S` of it, with `m` its positive multiplicity. The small- and large-multiplicity parts together span
a semisimple module, and a ring element fixes the large part pointwise exactly when it fixes each
chosen constituent of large multiplicity pointwise.
-/

@[expose] public section

namespace Erdos1162

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The multiplicity of an isotypic component: its composition length, the number of simple
summands in a decomposition of the component. -/
noncomputable def isotypicMultiplicity (c : isotypicComponents R M) : ℕ :=
  (Module.length R (c : Submodule R M)).toNat

/-- An isomorphism of an isotypic component with a power of a simple module has the multiplicity
of the component as its exponent. -/
theorem isotypicMultiplicity_eq_of_linearEquiv (c : isotypicComponents R M) {S : Type*}
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] {n : ℕ}
    (e : (c : Submodule R M) ≃ₗ[R] (Fin n → S)) : isotypicMultiplicity c = n := by
  simp [isotypicMultiplicity, e.length_eq]

/-- An isotypic component of a finite semisimple module is isomorphic to the power of any simple
submodule of it, with exponent the multiplicity of the component. -/
theorem nonempty_linearEquiv_pi_isotypicMultiplicity [Finite M] [IsSemisimpleModule R M]
    (c : isotypicComponents R M) {S : Submodule R M} [IsSimpleModule R S]
    (hS : S ≤ c) : Nonempty ((c : Submodule R M) ≃ₗ[R] (Fin (isotypicMultiplicity c) → S)) := by
  have hiso : IsIsotypicOfType R (c : Submodule R M) S := by
    rw [eq_isotypicComponent_of_le c.2 hS]
    exact IsIsotypicOfType.isotypicComponent R M S
  obtain ⟨n, ⟨e⟩⟩ := hiso.linearEquiv_fun
  rw [isotypicMultiplicity_eq_of_linearEquiv c e]
  exact ⟨e⟩

/-- Every isotypic component of a finite semisimple module has positive multiplicity. -/
theorem isotypicMultiplicity_pos [Finite M] [IsSemisimpleModule R M]
    (c : isotypicComponents R M) : 0 < isotypicMultiplicity c := by
  obtain ⟨S, hS, hc⟩ := c.2
  have hle : S ≤ c := by
    rw [hc]
    exact S.le_isotypicComponent
  obtain ⟨e⟩ := nonempty_linearEquiv_pi_isotypicMultiplicity c hle
  refine Nat.pos_of_ne_zero fun h => ?_
  have : IsEmpty (Fin (isotypicMultiplicity c)) := by
    rw [h]
    infer_instance
  exact not_subsingleton (c : Submodule R M) e.toEquiv.subsingleton

variable (R M) in
/-- A choice of constituents of a module: for every isotypic component, a simple submodule of it
and an isomorphism of the component with the power of that submodule whose exponent is the
multiplicity of the component. -/
structure IsotypicConstituents where
  constituent : isotypicComponents R M → Submodule R M
  isSimpleModule_constituent (c : isotypicComponents R M) : IsSimpleModule R (constituent c)
  constituent_le (c : isotypicComponents R M) : constituent c ≤ c
  linearEquiv (c : isotypicComponents R M) :
    (c : Submodule R M) ≃ₗ[R] (Fin (isotypicMultiplicity c) → ↥(constituent c))

attribute [instance] IsotypicConstituents.isSimpleModule_constituent

variable (R M) in
/-- A finite semisimple module has a choice of constituents. -/
theorem nonempty_isotypicConstituents [Finite M] [IsSemisimpleModule R M] :
    Nonempty (IsotypicConstituents R M) := by
  choose S hS hc using fun c : isotypicComponents R M =>
    (c.2 : ∃ S : Submodule R M, IsSimpleModule R S ∧ (c : Submodule R M) = isotypicComponent R M S)
  have hle (c : isotypicComponents R M) : S c ≤ c := by
    rw [hc c]
    exact (S c).le_isotypicComponent
  exact ⟨{
    constituent := S
    isSimpleModule_constituent := hS
    constituent_le := hle
    linearEquiv := fun c =>
      have := hS c
      (nonempty_linearEquiv_pi_isotypicMultiplicity c (hle c)).some }⟩

variable (R M) in
/-- The isotypic components of multiplicity at most `t`. -/
def smallMultiplicityComponents (t : ℕ) : Set (isotypicComponents R M) :=
  {c | isotypicMultiplicity c ≤ t}

variable (R M) in
/-- The isotypic components of multiplicity greater than `t`. -/
def largeMultiplicityComponents (t : ℕ) : Set (isotypicComponents R M) :=
  {c | t < isotypicMultiplicity c}

variable (R M) in
/-- The part of small multiplicity: the sum of the isotypic components of multiplicity at most
`t`. -/
def smallMultiplicityPart (t : ℕ) : Submodule R M :=
  ⨆ c ∈ smallMultiplicityComponents R M t, (c : Submodule R M)

variable (R M) in
/-- The part of large multiplicity: the sum of the isotypic components of multiplicity greater
than `t`. -/
def largeMultiplicityPart (t : ℕ) : Submodule R M :=
  ⨆ c ∈ largeMultiplicityComponents R M t, (c : Submodule R M)

/-- An isotypic component of multiplicity at most `t` lies in the part of small multiplicity. -/
theorem le_smallMultiplicityPart {t : ℕ} {c : isotypicComponents R M}
    (hc : c ∈ smallMultiplicityComponents R M t) :
    (c : Submodule R M) ≤ smallMultiplicityPart R M t :=
  le_iSup₂ (f := fun (c : isotypicComponents R M) (_ : c ∈ smallMultiplicityComponents R M t) =>
    (c : Submodule R M)) c hc

/-- An isotypic component of multiplicity greater than `t` lies in the part of large
multiplicity. -/
theorem le_largeMultiplicityPart {t : ℕ} {c : isotypicComponents R M}
    (hc : c ∈ largeMultiplicityComponents R M t) :
    (c : Submodule R M) ≤ largeMultiplicityPart R M t :=
  le_iSup₂ (f := fun (c : isotypicComponents R M) (_ : c ∈ largeMultiplicityComponents R M t) =>
    (c : Submodule R M)) c hc

variable (R M) in
/-- The parts of small and large multiplicity of a semisimple module span the module. -/
theorem smallMultiplicityPart_sup_largeMultiplicityPart [IsSemisimpleModule R M] (t : ℕ) :
    smallMultiplicityPart R M t ⊔ largeMultiplicityPart R M t = ⊤ := by
  refine top_unique ((sSup_isotypicComponents R M).symm.trans_le (sSup_le fun m hm => ?_))
  by_cases h : isotypicMultiplicity (⟨m, hm⟩ : isotypicComponents R M) ≤ t
  · exact le_sup_of_le_left (le_smallMultiplicityPart (c := ⟨m, hm⟩) h)
  · exact le_sup_of_le_right (le_largeMultiplicityPart (c := ⟨m, hm⟩) (not_le.mp h))

/-- A ring element fixes the part of large multiplicity pointwise exactly when it fixes pointwise
the constituent of every isotypic component of multiplicity greater than `t`. -/
theorem IsotypicConstituents.smul_eq_self_on_largeMultiplicityPart_iff
    (κ : IsotypicConstituents R M) (t : ℕ) (r : R) :
    (∀ x ∈ largeMultiplicityPart R M t, r • x = x) ↔
      ∀ c ∈ largeMultiplicityComponents R M t, ∀ s ∈ κ.constituent c, r • s = s := by
  constructor
  · intro h c hc s hs
    exact h s (le_largeMultiplicityPart hc (κ.constituent_le c hs))
  · intro h x hx
    have hcomp (c : isotypicComponents R M) (hc : c ∈ largeMultiplicityComponents R M t)
        (y : M) (hy : y ∈ (c : Submodule R M)) : r • y = y := by
      let e := κ.linearEquiv c
      have he : e (r • ⟨y, hy⟩) = e ⟨y, hy⟩ := by
        rw [map_smul]
        funext i
        exact Subtype.ext (h c hc _ (e ⟨y, hy⟩ i).2)
      exact congrArg Subtype.val (e.injective he)
    unfold largeMultiplicityPart at hx
    refine Submodule.iSup_induction _ (motive := fun x => r • x = x) hx (fun c y hy => ?_)
      (smul_zero r) (fun y z hy hz => by rw [smul_add, hy, hz])
    exact Submodule.iSup_induction _ (motive := fun x => r • x = x) hy
      (fun hc z hz => hcomp c hc z hz) (smul_zero r) (fun y z hy hz => by rw [smul_add, hy, hz])

end Erdos1162
