module

public import Erdos1162.TwoLayerRaising

/-! Shear families supplied by four unrelated shear labels.

Two more kinds of families of shear sets, used with the raising relation of two-layer monomials.
The triangle family `𝒜^△_k` opposite a variable `k` consists of `{k}` and the subsets of
`{0, 1, 2, 3} \ {k}` with at most two elements; for `k = 0` it is the common family `𝒜_c`. The
quadratic family `𝒜^P` of a set `P` of labels consists of the sets with at most one element and
the digit sets of the members of `P`.

Let `G` be a set of indices closed downwards and `Y ⊆ G` a set of at least four indices whose
digit sets are pairwise incomparable. Either every member of `Y` has one variable, or `G` contains
every index whose digit set lies in `𝒜^P` for a set `P` of at least four labels with two variables
each, or `G` contains every index whose digit set lies in some triangle family `𝒜^△_k`. If some but
not all digit sets of `Y` are singletons, one of them is `{k}` and the others are the three
two-element subsets of `{0, 1, 2, 3} \ {k}`; if none is a singleton, at least four two-element sets
lie below them. The finite part of the argument, on four members of `Y`, is checked by evaluation.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

section Families

/-- The triangle family `𝒜^△_k` of shear sets opposite the variable `k`: the set `{k}` and the sets
`T` of variables with `k ∉ T` and `|T| ≤ 2`; eight sets. -/
def triangleShearFamily (k : Fin 4) : Finset (Finset (Fin 4)) :=
  insert {k} (Finset.univ.filter fun T => k ∉ T ∧ T.card ≤ 2)

/-- A set lies in the triangle family opposite `k` iff it is `{k}`, or it avoids `k` and has at
most two elements. -/
theorem mem_triangleShearFamily {k : Fin 4} {T : Finset (Fin 4)} :
    T ∈ triangleShearFamily k ↔ T = {k} ∨ k ∉ T ∧ T.card ≤ 2 := by
  simp [triangleShearFamily]

/-- Every triangle family has eight sets. -/
theorem card_triangleShearFamily (k : Fin 4) : (triangleShearFamily k).card = 8 := by
  revert k
  decide +kernel

/-- The triangle family opposite the variable `0` is the common family `𝒜_c`. -/
theorem triangleShearFamily_zero : triangleShearFamily 0 = commonShearFamily :=
  rfl

/-- The quadratic family `𝒜^P` of shear sets of a set `P` of labels: the sets with at most one
element and the digit sets `S(q)` of the labels `q ∈ P`. It is used when every label in `P` has two
variables. -/
def quadraticShearFamilyOfLabels (P : Finset (Fin 16)) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun T => T.card ≤ 1 ∨ ∃ q ∈ P, digitSet q = T

/-- A set lies in the quadratic family of `P` iff it has at most one element or it is the digit set
of a label in `P`. -/
theorem mem_quadraticShearFamilyOfLabels {P : Finset (Fin 16)} {T : Finset (Fin 4)} :
    T ∈ quadraticShearFamilyOfLabels P ↔ T.card ≤ 1 ∨ ∃ q ∈ P, digitSet q = T := by
  simp [quadraticShearFamilyOfLabels]

end Families

section Antichains

/-- The labels with two variables whose digit sets lie below that of one of `a, b, c, d`. -/
private def pairsBelow (a b c d : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter fun q => (digitSet q).card = 2 ∧
    (digitSet q ⊆ digitSet a ∨ digitSet q ⊆ digitSet b ∨ digitSet q ⊆ digitSet c ∨
      digitSet q ⊆ digitSet d)

set_option synthInstance.maxSize 1024 in
/-- The finite part of `shearFamily_cases_of_isAntichain`, checked at every four indices with
pairwise incomparable digit sets, the first of which is not a singleton: either the two-variable
labels below them number at least four and every set with at most one element lies below one of
them, or for some `k` every set of the triangle family opposite `k` lies below one of them. -/
private theorem shearFamily_cases_of_four :
    ∀ a b c d : Fin 16,
      (¬digitSet a ⊆ digitSet b ∧ ¬digitSet b ⊆ digitSet a) →
      (¬digitSet a ⊆ digitSet c ∧ ¬digitSet c ⊆ digitSet a) →
      (¬digitSet a ⊆ digitSet d ∧ ¬digitSet d ⊆ digitSet a) →
      (¬digitSet b ⊆ digitSet c ∧ ¬digitSet c ⊆ digitSet b) →
      (¬digitSet b ⊆ digitSet d ∧ ¬digitSet d ⊆ digitSet b) →
      (¬digitSet c ⊆ digitSet d ∧ ¬digitSet d ⊆ digitSet c) →
      (digitSet a).card ≠ 1 →
      (4 ≤ (pairsBelow a b c d).card ∧
        ∀ x : Fin 16, (digitSet x).card ≤ 1 →
          digitSet x ⊆ digitSet a ∨ digitSet x ⊆ digitSet b ∨ digitSet x ⊆ digitSet c ∨
            digitSet x ⊆ digitSet d) ∨
      ∃ k : Fin 4, ∀ x : Fin 16, (digitSet x = {k} ∨ k ∉ digitSet x ∧ (digitSet x).card ≤ 2) →
        digitSet x ⊆ digitSet a ∨ digitSet x ⊆ digitSet b ∨ digitSet x ⊆ digitSet c ∨
          digitSet x ⊆ digitSet d := by
  decide +kernel

/-- Four unrelated shear labels supply a family. Let `G` be a set of indices closed downwards, and
`Y ⊆ G` a set of at least four indices whose digit sets are pairwise incomparable under inclusion.
Then (a) every member of `Y` has exactly one variable; or (b) there is a set `P` of at least four
labels, each with exactly two variables, such that every index `b` with `S(b) ∈ 𝒜^P` lies in `G`;
or (c) for some `k` every index `b` with `S(b) ∈ 𝒜^△_k` lies in `G`. -/
theorem shearFamily_cases_of_isAntichain {G : Set (Fin 16)}
    (hG : ∀ a ∈ G, ∀ b, digitSet b ⊆ digitSet a → b ∈ G) {Y : Finset (Fin 16)}
    (hYG : (Y : Set (Fin 16)) ⊆ G) (hY : 4 ≤ Y.card)
    (hYanti : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (Y : Set (Fin 16))) :
    (∀ y ∈ Y, (digitSet y).card = 1) ∨
      (∃ P : Finset (Fin 16), 4 ≤ P.card ∧ (∀ q ∈ P, (digitSet q).card = 2) ∧
        ∀ b, digitSet b ∈ quadraticShearFamilyOfLabels P → b ∈ G) ∨
      ∃ k : Fin 4, ∀ b, digitSet b ∈ triangleShearFamily k → b ∈ G := by
  by_cases hall : ∀ y ∈ Y, (digitSet y).card = 1
  · exact Or.inl hall
  push Not at hall
  obtain ⟨a, haY, ha⟩ := hall
  have h3 : 2 < (Y.erase a).card := by
    rw [Finset.card_erase_of_mem haY]
    omega
  obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := Finset.two_lt_card_iff.mp h3
  rw [Finset.mem_erase] at hb hc hd
  -- distinct members of `Y` have incomparable digit sets
  have hinc {x y : Fin 16} (hx : x ∈ Y) (hy : y ∈ Y) (hxy : x ≠ y) :
      ¬digitSet x ⊆ digitSet y ∧ ¬digitSet y ⊆ digitSet x :=
    ⟨hYanti (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy,
      hYanti (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hx) (Ne.symm hxy)⟩
  -- an index below a member of `Y` lies in `G`
  have hbelow (x : Fin 16) (hx : digitSet x ⊆ digitSet a ∨ digitSet x ⊆ digitSet b ∨
      digitSet x ⊆ digitSet c ∨ digitSet x ⊆ digitSet d) : x ∈ G := by
    rcases hx with hx | hx | hx | hx
    · exact hG a (hYG (Finset.mem_coe.mpr haY)) x hx
    · exact hG b (hYG (Finset.mem_coe.mpr hb.2)) x hx
    · exact hG c (hYG (Finset.mem_coe.mpr hc.2)) x hx
    · exact hG d (hYG (Finset.mem_coe.mpr hd.2)) x hx
  rcases shearFamily_cases_of_four a b c d (hinc haY hb.2 (Ne.symm hb.1))
      (hinc haY hc.2 (Ne.symm hc.1)) (hinc haY hd.2 (Ne.symm hd.1)) (hinc hb.2 hc.2 hbc)
      (hinc hb.2 hd.2 hbd) (hinc hc.2 hd.2 hcd) ha with ⟨hcard, hsmall⟩ | ⟨k, hk⟩
  · refine Or.inr (Or.inl ⟨pairsBelow a b c d, hcard, fun q hq => ?_, fun x hx => ?_⟩)
    · exact (Finset.mem_filter.mp hq).2.1
    · rcases mem_quadraticShearFamilyOfLabels.mp hx with hx | ⟨q, hq, hqx⟩
      · exact hbelow x (hsmall x hx)
      · rw [digitSet_inj.mp hqx] at hq
        exact hbelow x (Finset.mem_filter.mp hq).2.2
  · exact Or.inr (Or.inr ⟨k, fun x hx => hbelow x (hk x (mem_triangleShearFamily.mp hx))⟩)

end Antichains

end Erdos1162.AlgebraicNormalForm
