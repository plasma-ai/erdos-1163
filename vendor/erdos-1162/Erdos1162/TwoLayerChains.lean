module

public import Erdos1162.TwoLayerRaising

/-! Chains of two-layer monomials for the common and the quadratic families.

For the common family `𝒜_c` of shear sets, and for the quadratic family `𝒜_Q` of each
two-element set `Q` of variables, the thirty-two two-layer monomials split into six
chains of the raising relation: any two monomials in the same chain are comparable, so
the one at the later position can be raised to the other. Consequently every antichain
of the raising relation has at most six elements. Six is the width of these orders, and
Dilworth's theorem guarantees a partition into six chains; the tables below give one for
each family, found by a maximum matching in the graph of strict comparabilities, built
with the monomials and their neighbours in increasing order of position for the common
family and in decreasing order for the quadratic families. Every pair within a chain is
checked by evaluation.

Each table lists the chain of the monomial at each position of a stacked vector: the
first row the lower monomials `(lower, a)`, the second the upper monomials `(upper, a)`,
for `a = 0, …, 15`. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

open TwoLayerMonomial

/-- If monomials with the same colour among six are comparable, an antichain has at most six
elements. -/
private theorem card_le_six_of_chainColouring {r : TwoLayerMonomial → TwoLayerMonomial → Prop}
    (χ : TwoLayerMonomial → Fin 6) (hχ : ∀ m m', χ m = χ m' → r m m' ∨ r m' m)
    {s : Finset TwoLayerMonomial} (hs : IsAntichain r (s : Set TwoLayerMonomial)) : s.card ≤ 6 := by
  have h := Finset.card_le_card_of_injOn χ (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) fun m hm m' hm' hmm' => by
      by_contra hne
      rcases hχ m m' hmm' with h' | h'
      · exact hs hm hm' hne h'
      · exact hs hm' hm (Ne.symm hne) h'
  rwa [Finset.card_univ, Fintype.card_fin] at h

section Common

/-- The chain of a two-layer monomial in the chosen partition of the thirty-two two-layer
monomials into six chains of the raising relation for the common family, read from a table by
the position of the monomial. -/
def commonChain (m : TwoLayerMonomial) : Fin 6 :=
  ![0, 0, 2, 0, 3, 3, 2, 0, 5, 5, 4, 5, 1, 3, 1, 0,
    4, 5, 4, 0, 1, 5, 1, 5, 2, 2, 4, 4, 3, 2, 1, 0] (position m)

/-- Two two-layer monomials in the same chain of the common family are comparable under the
raising relation for `𝒜_c`. -/
theorem raisingRelation_or_raisingRelation_of_commonChain_eq {m m' : TwoLayerMonomial}
    (h : commonChain m = commonChain m') :
    RaisingRelation commonShearFamily m m' ∨ RaisingRelation commonShearFamily m' m := by
  revert m m'
  decide +kernel

/-- The oriented form: if two two-layer monomials lie in the same chain of the common family and
`p(m') ≤ p(m)`, then `m ⪰_{𝒜_c} m'`. -/
theorem raisingRelation_of_commonChain_eq {m m' : TwoLayerMonomial}
    (h : commonChain m = commonChain m') (hp : position m' ≤ position m) :
    RaisingRelation commonShearFamily m m' :=
  raisingRelation_of_position_le (raisingRelation_or_raisingRelation_of_commonChain_eq h) hp

/-- Every antichain of the raising relation for the common family has at most six elements. -/
theorem card_le_six_of_isAntichain_commonShearFamily {s : Finset TwoLayerMonomial}
    (hs : IsAntichain (RaisingRelation commonShearFamily) (s : Set TwoLayerMonomial)) :
    s.card ≤ 6 :=
  card_le_six_of_chainColouring commonChain
    (fun _ _ => raisingRelation_or_raisingRelation_of_commonChain_eq) hs

end Common

section Quadratic

/-- The chain of a two-layer monomial in the chosen partition of the thirty-two two-layer
monomials into six chains of the raising relation for the quadratic family of `Q`, read from the
table of `Q` by the position of the monomial. The six tables are indexed by the six two-element
sets `Q`, through their indices `3, 5, 6, 9, 10, 12`; other sets get the constant colouring. -/
def quadraticChain (Q : Finset (Fin 4)) (m : TwoLayerMonomial) : Fin 6 :=
  (match (ofDigitSet Q).val with
    | 3 =>
      ![0, 5, 2, 1, 4, 3, 4, 1, 0, 5, 2, 5, 0, 3, 0, 1,
        2, 4, 5, 5, 0, 4, 3, 3, 2, 1, 2, 2, 0, 1, 0, 0]
    | 5 =>
      ![0, 5, 1, 2, 4, 3, 4, 4, 0, 5, 1, 5, 0, 3, 0, 3,
        1, 1, 5, 5, 4, 4, 3, 3, 0, 1, 2, 2, 0, 1, 0, 0]
    | 6 =>
      ![2, 5, 0, 1, 3, 4, 3, 3, 2, 5, 0, 5, 2, 4, 0, 4,
        1, 5, 3, 5, 0, 4, 3, 3, 2, 1, 2, 2, 0, 1, 0, 0]
    | 9 =>
      ![4, 0, 5, 2, 1, 3, 1, 3, 4, 0, 5, 2, 4, 0, 4, 0,
        1, 1, 5, 5, 4, 4, 3, 3, 2, 1, 2, 2, 0, 1, 0, 0]
    | 10 =>
      ![0, 1, 5, 2, 4, 3, 4, 4, 0, 1, 5, 2, 0, 3, 0, 2,
        1, 1, 5, 5, 3, 4, 3, 3, 0, 1, 2, 2, 0, 1, 0, 0]
    | 12 =>
      ![3, 5, 1, 2, 4, 0, 4, 2, 3, 5, 1, 5, 3, 0, 1, 1,
        4, 5, 2, 5, 3, 4, 3, 3, 0, 1, 2, 2, 0, 1, 0, 0]
    | _ => fun _ => 0 : Fin (16 + 16) → Fin 6) (position m)

/-- For a two-element set `Q`, two two-layer monomials in the same chain of the quadratic family
of `Q` are comparable under the raising relation for `𝒜_Q`. -/
theorem raisingRelation_or_raisingRelation_of_quadraticChain_eq {Q : Finset (Fin 4)}
    (hQ : Q.card = 2) {m m' : TwoLayerMonomial} (h : quadraticChain Q m = quadraticChain Q m') :
    RaisingRelation (quadraticShearFamily Q) m m' ∨
      RaisingRelation (quadraticShearFamily Q) m' m := by
  revert m m'
  revert Q
  decide +kernel

/-- The oriented form: for a two-element set `Q`, if two two-layer monomials lie in the same
chain of the quadratic family of `Q` and `p(m') ≤ p(m)`, then `m ⪰_{𝒜_Q} m'`. -/
theorem raisingRelation_of_quadraticChain_eq {Q : Finset (Fin 4)} (hQ : Q.card = 2)
    {m m' : TwoLayerMonomial} (h : quadraticChain Q m = quadraticChain Q m')
    (hp : position m' ≤ position m) : RaisingRelation (quadraticShearFamily Q) m m' :=
  raisingRelation_of_position_le (raisingRelation_or_raisingRelation_of_quadraticChain_eq hQ h) hp

/-- For a two-element set `Q`, every antichain of the raising relation for the quadratic family
of `Q` has at most six elements. -/
theorem card_le_six_of_isAntichain_quadraticShearFamily {Q : Finset (Fin 4)} (hQ : Q.card = 2)
    {s : Finset TwoLayerMonomial}
    (hs : IsAntichain (RaisingRelation (quadraticShearFamily Q)) (s : Set TwoLayerMonomial)) :
    s.card ≤ 6 :=
  card_le_six_of_chainColouring (quadraticChain Q)
    (fun _ _ => raisingRelation_or_raisingRelation_of_quadraticChain_eq hQ) hs

end Quadratic

end Erdos1162.AlgebraicNormalForm
