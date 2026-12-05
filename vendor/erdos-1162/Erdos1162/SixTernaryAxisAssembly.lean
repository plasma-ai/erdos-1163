module

public import Erdos1162.SixTernaryQuotientDeletion
public import Erdos1162.TernaryExtensionComparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Even forward bound for six-point actions with a ternary kernel

Suppose `U ≤ S_6` maps onto `Q ≤ S_4` with `|Q| ≤ 8` and `q⁴ = 1` for all `q ∈ Q`. Assume the kernel
`A` has order three or nine and exponent three, and in order nine is self-centralizing with a
separating ternary character. If each `U`-normal line in `A` forces `|Q| ≤ 4` and `q² = 1` for all
`q ∈ Q`, with an element inverting `A` when `|Q| = 4`, then
`six_even_polynomial_of_signed_ternary_chart` gives the even polynomial forward bound for subgroups
inducing `U`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped commutatorElement

namespace Erdos1162

private theorem two_triple_intersection_ne_bot {G : Type} [Group G] (A N : Subgroup G)
    [A.Normal] [N.Normal] (hA : Subgroup.centralizer (A : Set G) ≤ A) (hN : N ≠ ⊥) :
    A ⊓ N ≠ ⊥ := by
  intro e
  have hc : ⁅N,A⁆ = ⊥ := by
    apply bot_unique
    exact (Subgroup.commutator_le_inf N A).trans (by rw [inf_comm,e])
  have hNA := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc).trans hA
  exact hN ((inf_eq_right.mpr hNA).symm.trans e)

private theorem card_ternary_image_mul_intersection {G : Type} [Group G]
    [Finite G] (A N : Subgroup G) [N.Normal] :
    Nat.card (A.map (QuotientGroup.mk' N)) * Nat.card (A ⊓ N : Subgroup G) = Nat.card A := by
  let f := (QuotientGroup.mk' N).comp A.subtype
  have hr : f.range = A.map (QuotientGroup.mk' N) := by
    rw [MonoidHom.range_comp,Subgroup.range_subtype]
  have hk : f.ker = (A ⊓ N).subgroupOf A := by
    ext x
    change (x.val : G ⧸ N) = 1 ↔ x.val ∈ A ∧ x.val ∈ N
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun h => ⟨x.property,h⟩,And.right⟩
  have hc := Subgroup.card_ker_mul_card_of_surjective f.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict,hr,hk,
    Nat.card_congr ((A ⊓ N).subgroupOfEquivOfLe inf_le_left).toEquiv,mul_comm] at hc
  exact hc

private theorem exists_axis_lift {G Q R : Type} [Group G] [Group Q] [Group R]
    (β : G →* Q) (hβ : Function.Surjective β)
    (π : G →* R) (hπ : Function.Surjective π) (hle : β.ker ≤ π.ker) :
    ∃ f : Q →* R, Function.Surjective f ∧ f.comp β = π := by
  choose s hs using hβ
  have hsame (x y : G) (h : β x = β y) : π x = π y := by
    have hk : x*y⁻¹ ∈ β.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
    have hp := MonoidHom.mem_ker.mp (hle hk)
    rwa [map_mul,map_inv,mul_inv_eq_one] at hp
  let f : Q →* R :=
    { toFun := fun q => π (s q)
      map_one' := by
        calc
          π (s 1) = π 1 := hsame _ _ ((hs 1).trans β.map_one.symm)
          _ = 1 := π.map_one
      map_mul' := by
        intro a b
        calc
          π (s (a*b)) = π (s a*s b) := hsame _ _ (by simp only [hs,map_mul])
          _ = π (s a) * π (s b) := π.map_mul _ _ }
  have hfactor (x : G) : f (β x) = π x := hsame _ _ (hs (β x))
  refine ⟨f,?_,MonoidHom.ext hfactor⟩
  intro y
  obtain ⟨x,rfl⟩ := hπ y
  exact ⟨β x,hfactor x⟩

private theorem ternary_inverting_element_moves_image {G Q : Type}
    [Group G] [Group Q] [Finite Q] (A : Subgroup G) [A.Normal]
    (hA : ∀ a : A, a ^ 3 = 1) (f : G →* Q) (hC : Nat.card (A.map f) = 3)
    (u : G) (hu : ∀ a : A, MulAut.conjNormal u a = a⁻¹) :
    ∃ (g : Q) (c : A.map f), g*c.val ≠ c.val*g := by
  let : Nontrivial (A.map f) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c,hc⟩ := exists_ne (1 : A.map f)
  obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp c.property
  refine ⟨f u,c,?_⟩
  intro hcomm
  have hinv : f a = (f a)⁻¹ := by
    have hc' : f u * f a = f a * f u := he.symm ▸ hcomm
    have hx := congrArg (fun x : A => f x.val) (hu ⟨a,ha⟩)
    change f (u*a*u⁻¹) = f a⁻¹ at hx
    rw [map_mul,map_mul,map_inv,map_inv,hc',mul_assoc,mul_inv_cancel,mul_one] at hx
    exact hx
  have hpow : f a ^ 3 = 1 := by
    rw [← map_pow,show a^3=1 from congrArg Subtype.val (hA ⟨a,ha⟩),map_one]
  have htwo : f a ^ 2 = 1 := by
    calc
      f a ^ 2 = f a * (f a)⁻¹ := (pow_two _).trans (congrArg (fun x => f a*x) hinv)
      _ = 1 := mul_inv_cancel _
  have hfa : f a = 1 := by rwa [show 3 = 2+1 by decide,pow_succ,htwo,one_mul] at hpow
  exact hc (Subtype.ext (he.symm.trans hfa))

/-- Join the literal signed quotient, the normal ternary rotations, and
the restriction forced by an invariant ternary line. -/
theorem six_even_polynomial_of_signed_ternary_chart
    (U : Subgroup (Perm (Fin 6))) {Q : Type} [Group Q] [Finite Q]
    (β : U →* Q) (hβ : Function.Surjective β)
    (ρ : Q →* Perm (Fin 4)) (hρ : Function.Injective ρ) (hQ : Nat.card Q ≤ 8)
    (hQpow : ∀ q : Q, q^4 = 1) (A : Subgroup U) [A.Normal] (hker : β.ker = A)
    (hK : Nat.card A = 3 ∨ Nat.card A = 9)
    (hKpow : ∀ k : A, k^3 = 1)
    (hfull : Nat.card A = 9 →
      Subgroup.centralizer (A : Set U) ≤ A ∧
        ∃ χ : A →* Multiplicative (ZMod 3),
          ∀ a : A, (∀ u : U, χ (MulAut.conjNormal u a) = 1) → a = 1)
    (hline : ∀ L : Subgroup U, L.Normal → L ≤ A → Nat.card L = 3 →
      Nat.card Q ≤ 4 ∧ (∀ q : Q, q^2 = 1) ∧
        (Nat.card Q = 4 → ∃ u : U, ∀ a : A, MulAut.conjNormal u a = a⁻¹)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  subst A
  let A := β.ker
  let e := QuotientGroup.quotientKerEquivOfSurjective β hβ
  have hcardQ : Nat.card (U ⧸ A) = Nat.card Q := Nat.card_congr e.toEquiv
  rcases hK with hK3 | hK9
  · obtain ⟨hc,hs,hi⟩ := hline A inferInstance le_rfl hK3
    obtain ⟨f,hf⟩ := ternary_extension_embeds_five A hK3 (hcardQ.symm ▸ hc) (by
      intro q
      apply e.injective
      rw [map_pow,map_one,hs]) (fun h => by
      obtain ⟨u,hu⟩ := hi (hcardQ.symm.trans h)
      have hh := ternary_inverting_element_moves_image A hKpow (MonoidHom.id U)
        (by simpa only [Subgroup.map_id] using hK3) u hu
      obtain ⟨g,c,hc⟩ := hh
      exact ⟨g,⟨c.val,by simpa only [Subgroup.map_id] using c.property⟩,hc⟩)
    exact even_local_action_polynomial_of_faithful_predecessor (by decide : 0 < 6) U f hf
  obtain ⟨hcentral,χ,hχ⟩ := hfull hK9
  apply six_ternary_quotient_even_polynomial U A hKpow (fun u => by
    change β (u^4)=1
    rw [map_pow,hQpow]) hcentral χ hχ
  intro N hNormal hN
  let : N.Normal := hNormal
  let π := QuotientGroup.mk' N
  let C := A.map π
  let : C.Normal := (inferInstance : A.Normal).map π (QuotientGroup.mk'_surjective N)
  have hInt := two_triple_intersection_ne_bot A N hcentral hN
  have hcard := card_ternary_image_mul_intersection A N
  have hdvd : Nat.card (A ⊓ N : Subgroup U) ∣ 9 :=
    ⟨Nat.card C,by rw [mul_comm, hcard]; exact hK9.symm⟩
  have hInt3 : 3 ≤ Nat.card (A ⊓ N : Subgroup U) := by
    have hInt1 : Nat.card (A ⊓ N : Subgroup U) ≠ 1 := fun h =>
      hInt (Subgroup.card_eq_one.mp h)
    have hb := Nat.le_of_dvd (by decide : 0 < 9) hdvd
    have small : ∀ k : Fin 10, (k : ℕ) ∣ 9 → (k : ℕ) ≠ 1 → 3 ≤ (k : ℕ) := by decide
    exact small ⟨Nat.card (A ⊓ N : Subgroup U),Nat.lt_succ_of_le hb⟩ hdvd hInt1
  have hs : Nat.card C = 1 ∨ Nat.card C = 3 := by
    have hd : Nat.card C ∣ 9 := ⟨_,hK9.symm.trans hcard.symm⟩
    have hl : 0 < Nat.card C := Nat.card_pos
    have hc : Nat.card C ≤ 3 := by nlinarith [hcard.trans hK9]
    have small : ∀ k : Fin 4, (k : ℕ) ∣ 9 → 0 < (k : ℕ) →
        (k : ℕ) = 1 ∨ (k : ℕ) = 3 := by decide
    exact small ⟨Nat.card C,Nat.lt_succ_of_le hc⟩ hd hl
  rcases hs with hC | hC
  · have hc' : C = ⊥ := Subgroup.card_eq_one.mp hC
    have hk : β.ker ≤ π.ker := by
      intro a ha
      have hp : π a ∈ C := Subgroup.mem_map_of_mem π ha
      rw [hc',Subgroup.mem_bot] at hp
      exact hp
    obtain ⟨f,hf,_⟩ := exists_axis_lift β hβ π (QuotientGroup.mk'_surjective N) hk
    obtain ⟨g,hg⟩ := exists_perm_embedding_of_small_epimorphic_image hQ ρ hρ f hf
    let i : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
    exact ⟨(Perm.viaEmbeddingHom i).comp g,(Perm.viaEmbeddingHom_injective i).comp hg⟩
  have hL : Nat.card (A ⊓ N : Subgroup U) = 3 := by
    rw [hC,hK9] at hcard
    omega
  obtain ⟨hc,hs,hi⟩ := hline (A ⊓ N) inferInstance inf_le_left hL
  let q := (QuotientGroup.mk' C).comp π
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective C).comp (QuotientGroup.mk'_surjective N)
  have hk : β.ker ≤ q.ker := by
    intro a ha
    exact (QuotientGroup.eq_one_iff (π a)).mpr (Subgroup.mem_map_of_mem π ha)
  obtain ⟨f,hf,_⟩ := exists_axis_lift β hβ q hq hk
  have hcardSm : Nat.card ((U ⧸ N) ⧸ C) ≤ Nat.card Q := Nat.card_le_card_of_surjective f hf
  apply ternary_extension_embeds_five C hC (hcardSm.trans hc)
  · intro c
    obtain ⟨y,rfl⟩ := hf c
    rw [← map_pow,hs,map_one]
  · intro he
    obtain ⟨u,hu⟩ := hi (le_antisymm hc (he ▸ hcardSm))
    exact ternary_inverting_element_moves_image A hKpow π hC u hu

end Erdos1162

/-- info: 'Erdos1162.six_even_polynomial_of_signed_ternary_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.six_even_polynomial_of_signed_ternary_chart
