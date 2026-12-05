module

public import Erdos1162.BinaryTreeColouringWeight
public import Erdos1162.TransitiveConstituent
import Mathlib.Tactic

/-!
# Fixed-colouring mass of binary permutation groups

The fixed-colouring mass of a permutation group is at most the product of the masses of its
transitive constituents on the orbits (`mass_le_orbit_product`). For every 2-group of degree `n` the
mass is at most `3^n` (`mass_le_three_pow`, also on unnumbered finite sets as
`mass_le_three_pow_of_finite`), and for `n > 0` it satisfies `3 · mass ≤ 2 · 3^n`
(`three_mul_mass_le_two_mul_three_pow`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.BinaryColouringWeight

variable {n : ℕ} (P : Subgroup (Perm (Fin n)))

/-- Restrict both the actual permutation and its fixed colouring to each
of the original action orbits. These data recover the original pair. -/
theorem mass_le_orbit_product [Fintype (orbitRel.Quotient P (Fin n))] :
    mass (fun g : P => g.val) ≤
      ∏ o : orbitRel.Quotient P (Fin n), mass (fun g : transitiveConstituent P o => g.val) := by
  let restrict (a : Σ g : P, Fixed (g.val : Perm (Fin n))) (o : orbitRel.Quotient P (Fin n)) :
      Σ g : transitiveConstituent P o, Fixed (g.val : Perm o.orbit) :=
    ⟨toTransitiveConstituent P o a.1, ⟨fun x => a.2.val x.val, fun x => a.2.property x.val⟩⟩
  have hi : Function.Injective restrict := by
    rintro ⟨g, c⟩ ⟨h, d⟩ he
    have hgh : g = h := simultaneousRestriction_injective (G := P) (funext fun o =>
      congrArg Sigma.fst (congrFun he o))
    subst h
    have hcd : c = d := by
      apply Subtype.ext
      funext x
      let o : orbitRel.Quotient P (Fin n) := Quotient.mk'' x
      let y : o.orbit := ⟨x, orbitRel.Quotient.mem_orbit.mpr rfl⟩
      exact congrArg (fun z : Σ z : transitiveConstituent P o, Fixed (z.val : Perm o.orbit) =>
        z.2.val y) (congrFun he o)
    exact congrArg (fun z => (⟨g, z⟩ : Σ g : P, Fixed (g.val : Perm (Fin n)))) hcd
  calc
    _ ≤ Nat.card (∀ o : orbitRel.Quotient P (Fin n),
          Σ g : transitiveConstituent P o, Fixed (g.val : Perm o.orbit)) :=
      Nat.card_le_card_of_injective restrict hi
    _ = _ := Nat.card_pi

private theorem mass_orbit_bound (hP : IsPGroup 2 P) (o : orbitRel.Quotient P (Fin n)) :
    3 * mass (fun g : transitiveConstituent P o => g.val) ≤ 2 * 3^(Nat.card o.orbit) := by
  obtain ⟨d, hd⟩ := hP.card_orbit o.out
  rw [← orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq'] at hd
  rw [hd]
  exact mass_pow_two_le (transitiveConstituent P o)
    (hP.of_surjective _ (toTransitiveConstituent_surjective o)) d hd

private theorem orbit_total [Fintype (orbitRel.Quotient P (Fin n))] :
    (∑ o : orbitRel.Quotient P (Fin n), Nat.card o.orbit) = n := by
  rw [← Nat.card_sigma]
  exact (Nat.card_congr (MulAction.selfEquivSigmaOrbits' P (Fin n)).symm).trans (Nat.card_fin n)

/-- The fixed-colouring mass of every binary permutation group is at most
three to the point degree, including the empty action. -/
theorem mass_le_three_pow (hP : IsPGroup 2 P) :
    mass (fun g : P => g.val) ≤ 3^n := by
  classical
  let : Fintype (orbitRel.Quotient P (Fin n)) := Fintype.ofFinite _
  refine (mass_le_orbit_product P).trans ?_
  calc
    _ ≤ ∏ o : orbitRel.Quotient P (Fin n), 3^(Nat.card o.orbit) := by
      apply Finset.prod_le_prod
      intro o _
      have h := mass_orbit_bound P hP o
      omega
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, orbit_total P]

/-- A nonempty action retains the factor two thirds from at least one
power-of-two orbit. -/
theorem three_mul_mass_le_two_mul_three_pow (hP : IsPGroup 2 P) (hn : 0 < n) :
    3 * mass (fun g : P => g.val) ≤ 2 * 3^n := by
  classical
  let : Fintype (orbitRel.Quotient P (Fin n)) := Fintype.ofFinite _
  let o : orbitRel.Quotient P (Fin n) := Quotient.mk'' (⟨0, hn⟩ : Fin n)
  let s := (Finset.univ : Finset (orbitRel.Quotient P (Fin n))).erase o
  let a (o : orbitRel.Quotient P (Fin n)) := mass (fun g : transitiveConstituent P o => g.val)
  let c (o : orbitRel.Quotient P (Fin n)) := 3^(Nat.card o.orbit)
  have hprod : (∏ j ∈ s, a j) ≤ ∏ j ∈ s, c j := by
    apply Finset.prod_le_prod
    intro j _
    have h := mass_orbit_bound P hP j
    change 3*a j ≤ 2*c j at h
    omega
  have ha : 3*a o ≤ 2*c o := mass_orbit_bound P hP o
  have ha' : a o * (∏ j ∈ s, a j) = ∏ j, a j :=
    Finset.mul_prod_erase _ _ (Finset.mem_univ o)
  have hc' : c o * (∏ j ∈ s, c j) = 3^n := by
    rw [show c o * (∏ j ∈ s, c j) = ∏ j, c j from
      Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
    change (∏ j : orbitRel.Quotient P (Fin n), 3^(Nat.card j.orbit)) = _
    rw [Finset.prod_pow_eq_pow_sum, orbit_total P]
  calc
    _ ≤ 3 * ∏ j, a j := Nat.mul_le_mul_left 3 (mass_le_orbit_product P)
    _ = (3*a o) * ∏ j ∈ s, a j := by rw [← ha', mul_assoc]
    _ ≤ (2*c o) * ∏ j ∈ s, c j := Nat.mul_le_mul ha hprod
    _ = _ := by rw [mul_assoc, hc']

/-- The same estimate on an unnumbered finite point set. -/
theorem mass_le_three_pow_of_finite {X : Type*} [Finite X] (Q : Subgroup (Perm X))
    (hQ : IsPGroup 2 Q) :
    mass (fun g : Q => g.val) ≤ 3^(Nat.card X) := by
  let e := Finite.equivFin X
  let r := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hr : Function.Injective r := e.permCongrHom.injective.comp Subtype.val_injective
  let q := MonoidHom.ofInjective hr
  have he (g : Q) (x : X) : e (g.val x) = (q g).val (e x) := by
    change e (g.val x) = e (g.val (e.symm (e x)))
    rw [e.symm_apply_apply]
  rw [mass_congr q.toEquiv e _ _ he]
  exact mass_le_three_pow r.range (hQ.of_equiv q)

end Erdos1162.BinaryColouringWeight
