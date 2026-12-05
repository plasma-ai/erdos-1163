module

public import Erdos1162.EvenPredecessorNormalAxes
public import Erdos1162.PowerCharacterEpimorphisms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Even forward bound from ternary rotations on six points

Every group of order at most `v` embeds in `S_v`, as does every quotient of a subgroup `G ≤ S_v`
with `|G| ≤ 2v`. Suppose `U ≤ S_6` has a normal subgroup `A` containing its centralizer in `U` and
every fourth power in `U`, with `a³ = 1` for all `a ∈ A`. If the conjugates of a ternary character
of `A` separate its elements and every proper quotient of `U` acts faithfully on five labels,
`six_ternary_quotient_even_polynomial` gives the even polynomial forward bound for subgroups
inducing `U`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction

namespace Erdos1162

/-- A finite group of order at most the chosen degree acts faithfully on
that many labels through its regular action. -/
theorem exists_perm_embedding_of_card_le {G : Type} [Group G] [Finite G]
    {v : ℕ} (hG : Nat.card G ≤ v) :
    ∃ f : G →* Perm (Fin v), Function.Injective f := by
  let ρ := MulAction.toPermHom G G
  have hρ : Function.Injective ρ := by
    intro x y h
    have h₁ := congrArg (fun g : Perm G => g 1) h
    change x*1 = y*1 at h₁
    simpa only [mul_one] using h₁
  let e := Finite.equivFin G
  let u := Fin.castLEEmb hG
  exact ⟨(Perm.viaEmbeddingHom u).comp (e.permCongrHom.toMonoidHom.comp ρ),
    (Perm.viaEmbeddingHom_injective u).comp (e.permCongrHom.injective.comp hρ)⟩

/-- Quotients of small groups already acting on v labels can retain
v labels when every proper quotient has order at most v. -/
theorem exists_perm_embedding_of_small_epimorphic_image
    {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] {v : ℕ}
    (hG : Nat.card G ≤ 2*v) (ρ : G →* Perm (Fin v)) (hρ : Function.Injective ρ)
    (f : G →* Q) (hf : Function.Surjective f) :
    ∃ g : Q →* Perm (Fin v), Function.Injective g := by
  by_cases hi : Function.Injective f
  · let e := MulEquiv.ofBijective f ⟨hi,hf⟩
    exact ⟨ρ.comp e.symm.toMonoidHom,hρ.comp e.symm.injective⟩
  · have hker : 2 ≤ Nat.card f.ker := by
      by_contra h
      apply hi
      apply (MonoidHom.ker_eq_bot_iff f).mp
      apply Subgroup.card_eq_one.mp
      exact le_antisymm (by omega) (Nat.card_pos (α := f.ker))
    have heq := Subgroup.card_ker_mul_card_of_surjective hf
    apply exists_perm_embedding_of_card_le
    nlinarith [Nat.mul_le_mul_right (Nat.card Q) hker]

/-- A marked six-point action with separating ternary rotations and
five-label comparisons for its proper quotients has the even forward row. -/
theorem six_ternary_quotient_even_polynomial
    (U : Subgroup (Perm (Fin 6))) (A : Subgroup U) [A.Normal]
    (hA : ∀ a : A, a ^ 3 = 1) (hU : ∀ u : U, u ^ 4 ∈ A)
    (hcentral : Subgroup.centralizer (A : Set U) ≤ A)
    (χ : A →* Multiplicative (ZMod 3))
    (hχ : ∀ a : A, (∀ u : U, χ (MulAut.conjNormal u a) = 1) → a = 1)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin 5), Function.Injective f) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  apply even_local_action_polynomial_of_proper_quotients (by decide : 2 ≤ 6) U
    (D := Nat.card (U ≃* U)) (a := 8/15) (Nat.cast_nonneg _) (by norm_num) (by norm_num) haxes
  filter_upwards [] with b
  exact fun J => epimorphism_card_le_of_power_character 3 A hA hU hcentral χ hχ J

end Erdos1162

/-- info: 'Erdos1162.six_ternary_quotient_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.six_ternary_quotient_even_polynomial
