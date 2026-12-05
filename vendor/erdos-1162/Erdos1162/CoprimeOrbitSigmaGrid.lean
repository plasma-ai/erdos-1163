module

public import Erdos1162.CoprimeProductOrbits

/-!
# Orbit grids of coprime product actions

For an action of `P × O` with `|P|` and `|O|` coprime, `orbitSigmaGrid` decomposes the set as a
disjoint union, over the orbits, of products of a `P`-coset space and an `O`-coset space. The
decomposition preserves the orbit index and is coordinatewise equivariant
(`orbitSigmaGrid_equivariant`), and each grid has the size of its orbit
(`orbitSigmaGrid_fibre_card`).
-/

@[expose] public section

namespace Erdos1162.CoprimeTransitiveFactors

/-- The orbits of the original product action. -/
abbrev OrbitGridIndex (P O X : Type) [Group P] [Group O] [MulAction (P × O) X] :=
  MulAction.orbitRel.Quotient (P × O) X

variable {P O X : Type} [Group P] [Group O] [MulAction (P × O) X]

/-- The first coset space in an orbit grid. -/
abbrev OrbitGridLeft (i : OrbitGridIndex P O X) :=
  P ⧸ ((MulAction.stabilizer (P × O) i.out).map (MonoidHom.fst P O))

/-- The second coset space in an orbit grid. -/
abbrev OrbitGridRight (i : OrbitGridIndex P O X) :=
  O ⧸ ((MulAction.stabilizer (P × O) i.out).map (MonoidHom.snd P O))

/-- A coprime product action decomposes as a disjoint union of orbit grids. -/
noncomputable def orbitSigmaGrid (hcop : Nat.Coprime (Nat.card P) (Nat.card O)) :
    X ≃ Σ i : OrbitGridIndex P O X, OrbitGridLeft i × OrbitGridRight i :=
  (MulAction.selfEquivSigmaOrbits (P × O) X).trans
    (Equiv.sigmaCongrRight fun i =>
      Equiv.ofBijective (cosetPairMap P O i.out) (cosetPairMap_bijective hcop i.out))

/-- The product action preserves the orbit index and acts coordinatewise in each grid. -/
theorem orbitSigmaGrid_equivariant (hcop : Nat.Coprime (Nat.card P) (Nat.card O))
    (g : P × O) (x : X) :
    orbitSigmaGrid hcop (g • x) =
      ⟨(orbitSigmaGrid hcop x).1,
        (g.1 • (orbitSigmaGrid hcop x).2.1, g.2 • (orbitSigmaGrid hcop x).2.2)⟩ := by
  let e := MulAction.selfEquivSigmaOrbits (P × O) X
  let y := e x
  have hindex : (e (g • x)).1 = y.1 :=
    MulAction.orbitRel.Quotient.quotient_smul_eq
  have hsnd {i j : OrbitGridIndex P O X} (hij : i = j)
      {a : MulAction.orbit (P × O) i.out} {b : MulAction.orbit (P × O) j.out}
      (hval : (a : X) = (b : X)) : HEq a b := by
    subst j
    exact heq_of_eq (Subtype.ext hval)
  have horbit : e (g • x) = ⟨y.1, g • y.2⟩ :=
    Sigma.ext hindex (hsnd hindex rfl)
  unfold orbitSigmaGrid
  change (Equiv.sigmaCongrRight fun i : OrbitGridIndex P O X =>
    Equiv.ofBijective (cosetPairMap P O i.out) (cosetPairMap_bijective hcop i.out)) (e (g • x)) = _
  rw [horbit]
  change (⟨y.1, cosetPairMap P O y.1.out (g • y.2)⟩ :
    Σ i : OrbitGridIndex P O X, OrbitGridLeft i × OrbitGridRight i) =
      ⟨y.1, (g.1 • (cosetPairMap P O y.1.out y.2).1,
        g.2 • (cosetPairMap P O y.1.out y.2).2)⟩
  rw [cosetPairMap_smul]

/-- The cardinality of each grid is the cardinality of the corresponding orbit. -/
theorem orbitSigmaGrid_fibre_card (hcop : Nat.Coprime (Nat.card P) (Nat.card O))
    (i : OrbitGridIndex P O X) :
    Nat.card (OrbitGridLeft i × OrbitGridRight i) = Nat.card (MulAction.orbit (P × O) i.out) := by
  rw [Nat.card_prod]
  exact (card_orbit_eq_index_mul_index_of_coprime hcop i.out).symm

end Erdos1162.CoprimeTransitiveFactors
