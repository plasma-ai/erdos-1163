module

public import Erdos1162.OddMarkedNormalAxes
public import Erdos1162.TwoTripleSixEven
import all Erdos1162.FiveActionDeletion
import all Erdos1162.SixTernaryAxisAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Odd forward bound for six points in two triples

If the even remainder has polynomial forward bounds, each transitive six-point action with two
minimal blocks of three points satisfies the odd polynomial forward bound
(`fixed_two_triple_six_odd_polynomial`), combining the signed quotient, the normal ternary rotations
and the restriction forced by an invariant ternary line. Summing over the finitely many local groups
gives `two_triple_six_odd_polynomial`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped Pointwise

namespace Erdos1162

/-- Join the literal signed quotient, the normal ternary rotations, and
the restriction forced by an invariant ternary line in odd ambient degree. -/
private theorem six_odd_polynomial_of_signed_ternary_chart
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
        (Nat.card Q = 4 → ∃ u : U, ∀ a : A, MulAut.conjNormal u a = a⁻¹))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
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
    exact odd_local_action_polynomial_of_faithful_predecessor
      (by decide : 2 ≤ 6) (by decide : Even 6) U f hf heven
  obtain ⟨hcentral,χ,hχ⟩ := hfull hK9
  have hpower (u : U) : u ^ 4 ∈ A := by
    change β (u^4) = 1
    rw [map_pow,hQpow]
  have hfullEpi : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card {f : J →* U // Function.Surjective f} : ℝ) ≤
        Nat.card (U ≃* U)*(2:ℝ)^((8/15:ℝ)*b) := by
    filter_upwards [] with b
    exact fun J => epimorphism_card_le_of_power_character 3 A hKpow hpower hcentral χ hχ J
  refine odd_local_action_polynomial_of_proper_quotients
    (by decide : 2 ≤ 6) (by decide : Even 6) U
    (D := Nat.card (U ≃* U)) (a := 8/15)
    (Nat.cast_nonneg _) (by norm_num) (by norm_num) ?_ hfullEpi heven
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


/-- The marked action with two minimal triples transfers to the even
predecessor in odd ambient degree. -/
theorem fixed_two_triple_six_odd_polynomial
    (U : Subgroup (Perm (Fin 6))) [IsPretransitive U (Fin 6)]
    {x : Fin 6} {D : Set (Fin 6)} (hD : IsMinimalBlock U x D)
    (hf : Nat.card D = 3) (ht : Nat.card (blockSystem U D) = 2)
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let B := hD.twoTripleWreathChart hf ht
  refine six_odd_polynomial_of_signed_ternary_chart U
    B.signed.rangeRestrict B.signed.rangeRestrict_surjective
    B.signedRangePermutation B.signedRangePermutation_injective B.signed_range_card_le_eight
    B.signed_range_pow_four B.rotations (MonoidHom.ker_rangeRestrict B.signed)
    B.rotations_card B.rotations_exp_three ?_ ?_ heven
  · intro h9
    exact ⟨B.centralizer_rotations_le h9,B.exists_separating_rotation_character⟩
  · intro L hNormal hL h3
    let : L.Normal := hNormal
    exact ⟨B.card_signed_range_le_four_of_invariant_line L hL h3,
      B.signed_range_square_eq_one_of_invariant_line L hL h3,
      B.exists_inverting_element_of_invariant_line L hL h3⟩

/-- Sum the odd forward bounds over the finite menu of literal
two-triple local groups. -/
theorem two_triple_six_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasOriginalTwoTripleSixAction H) := by
  let P (U : Subgroup (Perm (Fin 6))) : Prop :=
    ∃ hU : IsPretransitive U (Fin 6),
      letI := hU
      ∃ (x : Fin 6) (D : Set (Fin 6)), IsMinimalBlock U x D ∧
        Nat.card D = 3 ∧ Nat.card (blockSystem U D) = 2
  let T := {U : Subgroup (Perm (Fin 6)) // P U}
  have hrows := odd_family_polynomial_exists_finite
    (fun t : T => fun _ H => ∃ u, InducesLocalAction H u t.val)
    (fun t => by
      obtain ⟨hU,x,D,hD,hf,ht⟩ := t.property
      let : IsPretransitive t.val (Fin 6) := hU
      exact fixed_two_triple_six_odd_polynomial t.val hD hf ht heven)
  apply hrows.mono
  intro n _ H h
  obtain ⟨U,hU,⟨x,D,hD,hf,ht⟩,u,hu⟩ := h
  exact ⟨⟨U,hU,x,D,hD,hf,ht⟩,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.two_triple_six_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.two_triple_six_odd_polynomial
