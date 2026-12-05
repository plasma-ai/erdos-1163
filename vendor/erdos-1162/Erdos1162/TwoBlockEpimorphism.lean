module

public import Erdos1162.LabelledBlockWreathChart
public import Erdos1162.NormalPrimeCycleCharacters
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Epimorphisms onto subgroups of a two-block wreath product

For a faithful `U → D ≀ S_2` with transitive top, let `L` be the coordinate image of the block
stabilizer. If each subgroup of `J` has at most `A` epimorphisms onto `L`,
`two_block_subgroup_epimorphism_le` bounds the epimorphisms `J → U` by `|U|² A` times the number of
epimorphisms `J → S_2`. For positive `p`, if `C p^⌊b/p⌋` bounds epimorphisms onto `L` for every `b`
and `J ≤ S_b`, then `two_block_subgroup_epimorphism_le_general` bounds epimorphisms onto `U` by
`|U|² C 2^⌊b/2⌋ p^⌊b/p⌋`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

abbrev TwoBlockOnto (G Q : Type) [Group G] [Group Q] :=
  {f : G →* Q // Function.Surjective f}

private noncomputable def ontoCongrSource {G H Q : Type} [Group G] [Group H] [Group Q]
    (e : G ≃* H) : TwoBlockOnto G Q ≃ TwoBlockOnto H Q where
  toFun f := ⟨f.val.comp e.symm.toMonoidHom,f.property.comp e.symm.surjective⟩
  invFun f := ⟨f.val.comp e.toMonoidHom,f.property.comp e.surjective⟩
  left_inv f := by ext x; change f.val (e.symm (e x)) = f.val x; rw [e.symm_apply_apply]
  right_inv f := by ext x; change f.val (e (e.symm x)) = f.val x; rw [e.apply_symm_apply]

private local instance finiteTwoBlockHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

abbrev TwoBlockTop := Perm (Fin 2)

/-- The wreath on two actual block labels. -/
abbrev TwoBlockWreath (D : Type) [Group D] := WreathProduct D TwoBlockTop (Fin 2)

/-- The induced action on the two blocks of a faithful wreath embedding. -/
def two_block_subgroup_top {U D : Type} [Group U] [Group D]
    (ρ : U →* TwoBlockWreath D) : U →* TwoBlockTop :=
  WreathProduct.blockProjection.comp ρ

/-- One actual local action of the block stabilizer in the embedded subgroup. -/
def two_block_subgroup_coordinate {U D : Type} [Group U] [Group D]
    (ρ : U →* TwoBlockWreath D) : (two_block_subgroup_top ρ).ker →* D where
  toFun u := (ρ u.val).left 0
  map_one' := by simp
  map_mul' u v := by
    change (ρ (u.val*v.val)).left 0 = _
    rw [map_mul,WreathProduct.mul_left_apply,
      show (ρ u.val).right = 1 from u.property]
    rfl

/-- For a faithful subgroup of the wreath with a transitive top, a full
epimorphism is recovered from one actual block coordinate and its top lifts. -/
theorem two_block_subgroup_epimorphism_le {J U D : Type} [Group J] [Finite J]
    [Group U] [Finite U] [Group D] [Finite D]
    (ρ : U →* TwoBlockWreath D) (hρ : Function.Injective ρ)
    (htop : Function.Surjective (two_block_subgroup_top ρ)) (A : ℕ)
    (hA : ∀ F : Subgroup J, Nat.card (TwoBlockOnto F (two_block_subgroup_coordinate ρ).range) ≤ A) :
    Nat.card (TwoBlockOnto J U) ≤
      Nat.card U^Nat.card TwoBlockTop * A * Nat.card (TwoBlockOnto J TwoBlockTop) := by
  classical
  let W := TwoBlockWreath D
  let top := two_block_subgroup_top ρ
  let C := (two_block_subgroup_coordinate ρ).range
  let map (φ : TwoBlockOnto J U) : TwoBlockOnto J TwoBlockTop :=
    ⟨top.comp φ.val,htop.comp φ.property⟩
  let : Fintype (TwoBlockOnto J TwoBlockTop) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv map),Nat.card_sigma]
  have hfibre (θ : TwoBlockOnto J TwoBlockTop) :
      Nat.card {φ // map φ = θ} ≤ Nat.card U^Nat.card TwoBlockTop * A := by
    choose s hs using θ.property
    let F := θ.val.ker
    let L := {φ // map φ = θ}
    let w (φ : L) := ρ.comp φ.val.val
    have projection (φ : L) (g : J) : (w φ g).right = θ.val g :=
      DFunLike.congr_fun (congrArg Subtype.val φ.property) g
    have projects_one (φ : L) (k : F) : (w φ k.val).right = 1 :=
      (projection φ k.val).trans k.property
    let lift (φ : L) : F →* top.ker := (φ.val.val.comp F.subtype).codRestrict top.ker (projects_one φ)
    have hlift (φ : L) : Function.Surjective (lift φ) := by
      intro u
      obtain ⟨g,hg⟩ := φ.val.property u.val
      have hm : g ∈ F := (projection φ g).symm.trans (by rw [show w φ g = ρ u.val from congrArg ρ hg]; exact u.property)
      exact ⟨⟨g,hm⟩,Subtype.ext hg⟩
    let coord (φ : L) := (two_block_subgroup_coordinate ρ).rangeRestrict.comp (lift φ)
    have hcoord (φ : L) : Function.Surjective (coord φ) :=
      (two_block_subgroup_coordinate ρ).rangeRestrict_surjective.comp (hlift φ)
    let enc (φ : L) : (TwoBlockTop → U) × TwoBlockOnto F C :=
      (fun t => φ.val.val (s t),⟨coord φ,hcoord φ⟩)
    have hi : Function.Injective enc := by
      intro φ χ h
      have hev : ∀ t, φ.val.val (s t) = χ.val.val (s t) := congrFun (congrArg Prod.fst h)
      have hevρ (t : TwoBlockTop) : w φ (s t) = w χ (s t) := congrArg ρ (hev t)
      have hleft (k : F) : (w φ k.val).left 0 = (w χ k.val).left 0 := by
        have hcoord := congrArg (fun z : (TwoBlockTop → U) × TwoBlockOnto F C => (z.2.val k).val) h
        exact hcoord
      let τ : TwoBlockTop := Equiv.swap 0 1
      let x := s τ
      have hτ : τ⁻¹ • (0 : Fin 2) = 1 := by decide
      have hright : (w φ x).right = τ := (projection φ x).trans (hs τ)
      have hres (g : F) : φ.val.val g.val = χ.val.val g.val := by
        apply hρ
        change w φ g.val = w χ g.val
        apply SemidirectProduct.ext
        · funext i
          fin_cases i
          · exact hleft g
          · have hm : x*g.val*x⁻¹ ∈ F := by
              change θ.val (x*g.val*x⁻¹) = 1
              simp [show θ.val g.val = 1 from g.property]
            have hh := hleft ⟨x*g.val*x⁻¹,hm⟩
            change (w φ (x*g.val*x⁻¹)).left 0 = (w χ (x*g.val*x⁻¹)).left 0 at hh
            rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,
              WreathProduct.conj_eq_inl _ (projects_one φ g),
              WreathProduct.conj_eq_inl _ (projects_one χ g)] at hh
            simp only [SemidirectProduct.left_inl] at hh
            rw [← hevρ τ,hright,hτ] at hh
            exact mul_left_cancel (mul_right_cancel hh)
        · exact (projects_one φ g).trans (projects_one χ g).symm
      apply Subtype.ext
      apply Subtype.ext
      apply MonoidHom.ext
      intro g
      let t := θ.val g
      have hm : (s t)⁻¹*g ∈ F := by
        change θ.val ((s t)⁻¹*g) = 1
        rw [map_mul,map_inv,hs]
        exact inv_mul_cancel t
      have hh := hres ⟨(s t)⁻¹*g,hm⟩
      change φ.val.val ((s t)⁻¹*g) = χ.val.val ((s t)⁻¹*g) at hh
      rw [map_mul,map_inv,map_mul,map_inv,hev] at hh
      exact mul_left_cancel hh
    exact (Nat.card_le_card_of_injective enc hi).trans (by
      rw [Nat.card_prod,Nat.card_fun]
      exact Nat.mul_le_mul_left _ (hA F))
  refine (Finset.sum_le_sum (fun θ _ => hfibre θ)).trans_eq ?_
  simp [Nat.card_eq_fintype_card,mul_comm]

private theorem pair_top_epi_card_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (TwoBlockOnto J TwoBlockTop) ≤ 2^(b/2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := Multiplicative (ZMod 2)
  let e : TwoBlockTop ≃* B := mulEquivOfPrimeCardEq (p := 2) (by rw [Nat.card_perm,Nat.card_fin]; decide)
    (by rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
  let f (φ : TwoBlockOnto J TwoBlockTop) : J →* B := e.toMonoidHom.comp φ.val
  let : Finite (J →* B) := Finite.of_injective (fun f : J →* B => (f : J → B)) DFunLike.coe_injective
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (MonoidHom.ext fun j =>
    e.injective (DFunLike.congr_fun h j))
  apply (Nat.card_le_card_of_injective f hf).trans
  exact permutation_prime_character_card_le Nat.prime_two J

/-- The full quotient maps are paid by the actual local image and one binary top map. -/
theorem two_block_subgroup_epimorphism_le_general {U D : Type} [Group U] [Finite U] [Group D] [Finite D]
    (ρ : U →* TwoBlockWreath D) (hρ : Function.Injective ρ)
    (htop : Function.Surjective (two_block_subgroup_top ρ)) (C p : ℕ)
    (hC : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (TwoBlockOnto J (two_block_subgroup_coordinate ρ).range) ≤ C*p^(b/p))
    (b : ℕ) (J : Subgroup (Perm (Fin b))) :
    Nat.card (TwoBlockOnto J U) ≤ (Nat.card U^Nat.card TwoBlockTop*C) * (2^(b/2)*p^(b/p)) := by
  have ha (F : Subgroup J) : Nat.card (TwoBlockOnto F (two_block_subgroup_coordinate ρ).range) ≤ C*p^(b/p) := by
    let e := F.equivMapOfInjective J.subtype Subtype.val_injective
    refine (le_of_eq (Nat.card_congr (ontoCongrSource e))).trans ?_
    exact hC b (F.map J.subtype)
  apply (two_block_subgroup_epimorphism_le ρ hρ htop (C*p^(b/p)) ha).trans
  exact (Nat.mul_le_mul_left _ (pair_top_epi_card_le J)).trans_eq (by ring)


end Erdos1162

/-- info: 'Erdos1162.two_block_subgroup_epimorphism_le_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.two_block_subgroup_epimorphism_le_general
