module

public import Erdos1162.BinaryColouringWeight
import Mathlib.Tactic

/-!
# Colouring mass of binary tree groups

The colouring mass counts pairs of a group element and a two-colouring it fixes. `mass_congr`
preserves mass under intertwining bijections, and `mass_le_of_embedding` gives an upper bound when
the group elements embed and the point sets are identified by an intertwining bijection. The
recursion `tree_mass_succ` bounds the mass of the binary tree group on its depth-`d` leaves by
`2 · 3^(2^d)/3`, and `mass_pow_two_le` gives the same bound for every permutation 2-group on `2^d`
points.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Equiv
open scoped BigOperators

namespace Erdos1162.BinaryColouringWeight

/-- Transport fixed colourings along an intertwining bijection of point sets. -/
def fixedCongr {X Y : Type*} (e : X ≃ Y) (f : X → X) (g : Y → Y)
    (he : ∀ x, e (f x) = g (e x)) : Fixed f ≃ Fixed g where
  toFun c := ⟨c.val ∘ e.symm, fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Function.comp_apply, ← he, Equiv.symm_apply_apply]
    exact c.property x⟩
  invFun c := ⟨c.val ∘ e, fun x => by
    simpa only [Function.comp_apply, he] using c.property (e x)⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    simp
  right_inv c := by
    apply Subtype.ext
    funext x
    simp

theorem mass_congr {G H X Y : Type*} (q : G ≃ H) (e : X ≃ Y)
    (ρ : G → Perm X) (τ : H → Perm Y)
    (he : ∀ g x, e (ρ g x) = τ (q g) (e x)) :
    mass ρ = mass τ :=
  Nat.card_congr (Equiv.sigmaCongr q fun g => fixedCongr e _ _ (he g))

theorem mass_le_of_embedding {G H X Y : Type*} [Finite H] [Finite Y]
    (q : G ↪ H) (e : X ≃ Y) (ρ : G → Perm X) (τ : H → Perm Y)
    (he : ∀ g x, e (ρ g x) = τ (q g) (e x)) :
    mass ρ ≤ mass τ :=
  Nat.card_le_card_of_injective _
    (Function.Embedding.sigmaMap q fun g => (fixedCongr e _ _ (he g)).toEmbedding).injective

abbrev Tree (d : ℕ) := IteratedWreathProduct Bit d
abbrev Leaves (d : ℕ) := Fin d → Bit

/-- The faithful action of the binary tree group on the leaves at depth d. -/
def treeAction (d : ℕ) : Tree d →* Perm (Leaves d) :=
  iteratedWreathToPermHom Bit d

theorem treeAction_injective (d : ℕ) : Function.Injective (treeAction d) :=
  iteratedWreathToPermHomInj Bit d

private theorem tree_mass_zero : mass (treeAction 0) = 2 := by
  let x₀ : Leaves 0 := fun i => Fin.elim0 i
  let e : (Σ g : Tree 0, Fixed (treeAction 0 g)) ≃ Bool := {
    toFun f := f.2.val x₀
    invFun b := ⟨PUnit.unit, ⟨fun _ => b, fun _ => rfl⟩⟩
    left_inv := by
      rintro ⟨g, c⟩
      cases g
      let c' : Fixed (treeAction 0 PUnit.unit) := ⟨fun _ => c.val x₀, fun _ => rfl⟩
      have hc : c' = c := by
        apply Subtype.ext
        funext x
        exact congrArg c.val (funext fun i => Fin.elim0 i)
      exact congrArg
        (fun f => (⟨PUnit.unit, f⟩ : Σ g : Tree 0, Fixed (treeAction 0 g))) hc
    right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card]; decide)

theorem tree_mass_succ (d : ℕ) :
    mass (treeAction (d+1)) =
      mass (treeAction d)^2 + Nat.card (Tree d) * mass (treeAction d) := by
  let : MulAction (Tree d) (Leaves d) := MulAction.compHom _ (treeAction d)
  let e := Fin.succFunEquiv Bit d
  calc
    _ = mass (RegularWreathProduct.toPerm (Tree d) Bit (Leaves d)) := by
      apply mass_congr (Equiv.refl _) e
      intro g x
      change e (e.symm (RegularWreathProduct.toPerm (Tree d) Bit (Leaves d) g (e x))) =
        RegularWreathProduct.toPerm (Tree d) Bit (Leaves d) g (e x)
      exact e.apply_symm_apply _
    _ = _ := wreath_mass

/-- The counting bound and the order factor used in its inductive proof. -/
theorem tree_mass_and_order (d : ℕ) :
    3 * mass (treeAction d) ≤ 2 * 3^(2^d) ∧ 3 * Nat.card (Tree d) ≤ 3^(2^d) := by
  induction d with
  | zero =>
    rw [tree_mass_zero]
    simp [IteratedWreathProduct_zero]
  | succ d ih =>
    rw [show (2 : ℕ)^(d+1) = 2 * 2^d from pow_succ' _ _]
    constructor
    · rw [tree_mass_succ]
      exact mass_arithmetic_step ih.1 ih.2
    · change 3 * Nat.card (Tree d ≀ᵣ Bit) ≤ _
      rw [RegularWreathProduct.card, show Nat.card Bit = 2 from Nat.card_zmod 2]
      calc
        _ = 6 * Nat.card (Tree d)^2 := by ring
        _ ≤ 9 * Nat.card (Tree d)^2 := Nat.mul_le_mul_right _ (by decide)
        _ = (3 * Nat.card (Tree d)) * (3 * Nat.card (Tree d)) := by ring
        _ ≤ 3^(2^d) * 3^(2^d) := Nat.mul_le_mul ih.2 ih.2
        _ = _ := by rw [← pow_add]; congr 1; omega

/-- Every permutation binary group in power-of-two degree embeds into an
actual conjugate of the faithful tree action. -/
theorem mass_pow_two_le {X : Type*} [Finite X] (P : Subgroup (Perm X))
    (hP : IsPGroup 2 P) (d : ℕ) (hX : Nat.card X = 2^d) :
    3 * mass (fun g : P => g.val) ≤ 2 * 3^(2^d) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : X ≃ Leaves d := (Finite.equivFinOfCardEq hX).trans
    (Finite.equivFinOfCardEq (by rw [Nat.card_fun, Nat.card_fin, show Nat.card Bit = 2 from Nat.card_zmod 2])).symm
  let f := e.symm.permCongrHom.toMonoidHom.comp (treeAction d)
  have hf : Function.Injective f :=
    e.symm.permCongrHom.injective.comp (treeAction_injective d)
  let E := MonoidHom.ofInjective hf
  let S : Sylow 2 (Perm X) := Sylow.ofCard f.range (by
    rw [← Nat.card_congr E.toEquiv, IteratedWreathProduct.card,
      show Nat.card Bit = 2 from Nat.card_zmod 2, Nat.card_perm, hX,
      ← Nat.multiplicity_eq_factorization Nat.prime_two, Nat.Prime.multiplicity_factorial_pow Nat.prime_two])
  obtain ⟨T, hT⟩ := hP.exists_le_sylow
  obtain ⟨p, hp⟩ := MulAction.exists_smul_eq (Perm X) T S
  have hmap : P.map (MulAut.conj p).toMonoidHom ≤ f.range := by
    change P.map (MulAut.conj p).toMonoidHom ≤ (S : Subgroup (Perm X))
    rw [← hp, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    exact Subgroup.map_mono hT
  let q₀ : P → f.range := fun g => ⟨MulAut.conj p g.val, hmap ⟨g.val, g.property, rfl⟩⟩
  have hq₀ : Function.Injective q₀ := by
    intro a b hab
    apply Subtype.ext
    exact (MulAut.conj p).injective (congrArg Subtype.val hab)
  let q : P ↪ Tree d := ⟨E.symm ∘ q₀, E.symm.injective.comp hq₀⟩
  let u : X ≃ Leaves d := p.trans e
  have hq (g : P) : f (q g) = MulAut.conj p g.val :=
    congrArg Subtype.val (E.apply_symm_apply (q₀ g))
  have hintertwine (g : P) (x : X) : u (g.val x) = treeAction d (q g) (u x) := by
    have h := congrArg (fun a : Perm X => e (a (p x))) (hq g)
    change e (e.symm (treeAction d (q g) (e (p x)))) = e ((MulAut.conj p g.val) (p x)) at h
    simpa only [u, Equiv.trans_apply, Equiv.apply_symm_apply, MulAut.conj_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h.symm
  exact (Nat.mul_le_mul_left 3 (mass_le_of_embedding q u _ _ hintertwine)).trans
    (tree_mass_and_order d).1

end Erdos1162.BinaryColouringWeight
