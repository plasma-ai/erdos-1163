module

public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.InducedGroup
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Finite.Perm

/-!
# Transitive constituents

The orbits of an action of `G` on `X` are indexed by the quotient `orbitRel.Quotient G X` of the
points by the relation of lying in the same orbit; the orbit with index `O` is the nonempty subset
`O.orbit`, a point `x` has index `⟦x⟧` and lies in `⟦x⟧.orbit = G • x`, and the orbits partition
`X` (`MulAction.orbitRel.Quotient.mem_orbit`, `MulAction.IsPartition.of_orbits`).

The transitive constituent `G_O = transitiveConstituent G O ≤ Sym(O)` is the group induced by `G`
on the orbit `O`, reached through `π_O = toTransitiveConstituent G O`. The simultaneous restriction
`ρ = simultaneousRestriction G X : G →* ∏_O G_O` records the permutation of every orbit at once;
for a faithful action it is injective with surjective components, so `G` is a subdirect product of
its transitive constituents. For `H ≤ S_n` there are at most `n` orbits, and under the orbit cutoff
for `(T, H)` every transitive constituent has order at most `T!`.
-/

@[expose] public section

open MulAction

namespace Erdos1162

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- The transitive constituent `G_O ≤ Sym(O)` of `G` on the orbit with index `O`: the group induced
by `G` on the orbit. -/
abbrev transitiveConstituent (O : orbitRel.Quotient G X) : Subgroup (Equiv.Perm O.orbit) :=
  inducedGroup G O.orbit

/-- The restriction `π_O : G →* G_O` to the orbit with index `O`. -/
abbrev toTransitiveConstituent (O : orbitRel.Quotient G X) : G →* transitiveConstituent G O :=
  toInducedGroup G O.orbit

variable (X) in
/-- The simultaneous restriction `ρ : G →* ∏_O G_O`, recording the permutation of every orbit at
once: its component at `O` is `π_O`. -/
def simultaneousRestriction : G →* ∀ O : orbitRel.Quotient G X, transitiveConstituent G O :=
  MonoidHom.pi (toTransitiveConstituent G)

variable {G}

/-- The component of `ρ(g)` at the orbit `O` is `π_O(g)`. -/
@[simp]
theorem simultaneousRestriction_apply (g : G) (O : orbitRel.Quotient G X) :
    simultaneousRestriction G X g O = toTransitiveConstituent G O g :=
  rfl

/-- The permutation `π_O(g)` of the orbit `O` sends `y`, as a point of `X`, to `g • y`. -/
@[simp]
theorem val_toTransitiveConstituent_apply (O : orbitRel.Quotient G X) (g : G) (y : O.orbit) :
    (((toTransitiveConstituent G O g : Equiv.Perm O.orbit) y : O.orbit) : X) = g • (y : X) :=
  rfl

/-- Each restriction `π_O` maps `G` onto the transitive constituent `G_O`. -/
theorem toTransitiveConstituent_surjective (O : orbitRel.Quotient G X) :
    Function.Surjective (toTransitiveConstituent G O) :=
  toInducedGroup_surjective

/-- Each transitive constituent `G_O` is transitive on its orbit. -/
theorem isPretransitive_transitiveConstituent (O : orbitRel.Quotient G X) :
    IsPretransitive (transitiveConstituent G O) O.orbit :=
  inferInstance

/-- For a faithful action, the simultaneous restriction `ρ` is injective. -/
theorem simultaneousRestriction_injective [FaithfulSMul G X] :
    Function.Injective (simultaneousRestriction G X) := by
  intro g₁ g₂ h
  refine FaithfulSMul.eq_of_smul_eq_smul fun x : X => ?_
  have hx : x ∈ orbitRel.Quotient.orbit (Quotient.mk'' x : orbitRel.Quotient G X) :=
    orbitRel.Quotient.mem_orbit.mpr rfl
  have h' := congrFun h (Quotient.mk'' x)
  simp only [simultaneousRestriction_apply] at h'
  exact congrArg Subtype.val (congrArg (fun p : transitiveConstituent G _ => (p : Equiv.Perm _)
    ⟨x, hx⟩) h')

/-- The transitive constituent on an orbit with `m` points has order at most `m!`. -/
theorem card_transitiveConstituent_le [Finite X] (O : orbitRel.Quotient G X) :
    Nat.card (transitiveConstituent G O) ≤ (Nat.card O.orbit).factorial := by
  rw [← Nat.card_perm]
  exact Subgroup.card_le_card_group _

/-- An action on `n` numbered points has at most `n` orbits. -/
theorem card_orbitRel_quotient_le {n : ℕ} [MulAction G (Fin n)] :
    Nat.card (orbitRel.Quotient G (Fin n)) ≤ n := by
  simpa using Nat.card_le_card_of_surjective (Quotient.mk'' : Fin n → orbitRel.Quotient G (Fin n))
    Quotient.mk''_surjective

section Cutoff

variable {n T : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}

/-- Under the orbit cutoff for `(T, H)`, every orbit of `H` has fewer than `T` points. -/
theorem card_orbit_lt_of_hasOrbitCutoff (hT : HasOrbitCutoff T H)
    (O : orbitRel.Quotient H (Fin n)) : Nat.card O.orbit < T := by
  induction O using Quotient.inductionOn' with
  | h x => exact hT x

/-- Under the orbit cutoff for `(T, H)`, every transitive constituent of `H` has order at most
`T!`. -/
theorem card_transitiveConstituent_le_factorial (hT : HasOrbitCutoff T H)
    (O : orbitRel.Quotient H (Fin n)) : Nat.card (transitiveConstituent H O) ≤ T.factorial :=
  (card_transitiveConstituent_le O).trans
    (Nat.factorial_le (card_orbit_lt_of_hasOrbitCutoff hT O).le)

end Cutoff

end Erdos1162
