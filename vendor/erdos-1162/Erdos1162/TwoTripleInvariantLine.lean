module

public import Erdos1162.TwoTripleWreathChart
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.FinCases

/-!
# Invariant ternary lines in two-triple actions

`twoTripleDiagonalSigns` embeds `ℤˣ × S_2` in the signed wreath group on two triples, with image of
order four. For a two-triple chart of `U ≤ S_6` and a normal subgroup of `U` of order three
contained in the rotations, both coordinates of each nontrivial element of that subgroup are
nontrivial, and the signed image lies in the diagonal subgroup
(`signed_range_le_diagonal_of_invariant_line`), so it has order at most four and exponent two. When
it has order four, some element inverts every rotation
(`exists_inverting_element_of_invariant_line`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv
open scoped BigOperators

namespace Erdos1162

open WreathProduct

private theorem card_three_cases {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 3) (a : G) (ha : a ≠ 1) (x : G) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have ha₃ : a ^ 3 = 1 := by simpa only [hG] using (pow_card_eq_one' (x := a))
  have hinv : a⁻¹ ≠ a := by
    intro he
    apply ha
    have h₂ : a ^ 2 = 1 := by
      calc
        _ = a⁻¹*a := by rw [pow_two,he]
        _ = 1 := inv_mul_cancel _
    rw [show (3 : ℕ) = 2+1 by decide,pow_succ,h₂,one_mul] at ha₃
    exact ha₃
  have hne : (1 : G) ∉ ({a,a⁻¹} : Finset G) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨ha.symm,fun he => ha (inv_eq_one.mp he.symm)⟩
  have hcard : ({1,a,a⁻¹} : Finset G).card = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card,hG,Finset.card_insert_of_notMem hne,
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hinv.symm),
      Finset.card_singleton]
  have hx : x ∈ ({1,a,a⁻¹} : Finset G) :=
    (Finset.eq_univ_of_card _ hcard).symm ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hx

/-- A diagonal sign and a top permutation, acting on two triple blocks. -/
def twoTripleDiagonalSigns : (ℤˣ × Perm (Fin 2)) →* TwoTripleSignedWreath where
  toFun p := ⟨fun _ => p.1,p.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem twoTripleDiagonalSigns_injective : Function.Injective twoTripleDiagonalSigns := by
  intro x y h
  exact Prod.ext
    (congrArg (fun w : TwoTripleSignedWreath => w.left 0) h)
    (congrArg (fun w : TwoTripleSignedWreath => w.right) h)

theorem card_twoTripleDiagonalSigns_range : Nat.card twoTripleDiagonalSigns.range = 4 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective twoTripleDiagonalSigns_injective).toEquiv,
    Nat.card_prod,Nat.card_perm,Nat.card_fin,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int]
  decide

private def conjugatedRotationPair (c v : Fin 2 → Perm (Fin 3)) (σ : Perm (Fin 2)) :
    Fin 2 → Perm (Fin 3) :=
  fun i => c i * v (σ⁻¹ • i) * (c i)⁻¹

private theorem same_sign_of_line_test :
    ∀ (v c : Fin 2 → Perm (Fin 3)) (σ : Perm (Fin 2)),
      (∀ i, v i ≠ 1 ∧ Equiv.Perm.sign (v i) = 1) →
      (conjugatedRotationPair c v σ = v ∨
        conjugatedRotationPair c v σ = fun i => (v i)⁻¹) →
      Equiv.Perm.sign (c 0) = Equiv.Perm.sign (c 1) := by decide

namespace TwoTripleWreathChart

variable {U : Subgroup (Perm (Fin 6))} (B : TwoTripleWreathChart U)

private theorem line_conjugation_cases (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) (a : N) (ha : a ≠ 1) (g : U) :
    let k := Subgroup.inclusion hN a
    MulAut.conjNormal g k = k ∨ MulAut.conjNormal g k = k⁻¹ := by
  have hne : MulAut.conjNormal g a ≠ 1 :=
    fun he => ha ((MulAut.conjNormal g).injective (he.trans ((MulAut.conjNormal g).map_one).symm))
  rcases (card_three_cases h3 a ha (MulAut.conjNormal g a)).resolve_left hne with h | h
  · left
    exact congrArg (Subgroup.inclusion hN) h
  · right
    exact congrArg (Subgroup.inclusion hN) h

/-- Transitivity of the two blocks makes both values nontrivial in every
nonidentity element of an invariant ternary line. -/
theorem coordinates_nontrivial_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) (a : N) (ha : a ≠ 1) (i : Fin 2) :
    B.rotationCoordinates (Subgroup.inclusion hN a) i ≠ 1 := by
  intro hi
  let k := Subgroup.inclusion hN a
  obtain ⟨g,hg⟩ := B.swap_realized
  have h := B.rotationCoordinates_conj_val g k i
  have hc : B.rotationCoordinates (MulAut.conjNormal g k) i = 1 := by
    rcases B.line_conjugation_cases N hN h3 a ha g with h' | h'
    · rw [h']
      exact hi
    · rw [h',map_inv]
      change (B.rotationCoordinates k i)⁻¹ = 1
      rw [hi,inv_one]
  let j := (B.ρ g).right⁻¹ • i
  have hj : j ≠ i := by
    rw [show j = (Equiv.swap (0 : Fin 2) 1)⁻¹ • i by rw [← hg]]
    fin_cases i <;> decide
  have hk : B.rotationCoordinates k j = 1 := by
    rw [hc, Subgroup.coe_one] at h
    change (1 : Perm (Fin 3)) =
      (B.ρ g).left i * (B.rotationCoordinates k j).val * ((B.ρ g).left i)⁻¹ at h
    apply Subtype.ext
    have he := congrArg (fun x => ((B.ρ g).left i)⁻¹ * x * (B.ρ g).left i) h.symm
    simpa only [Subgroup.coe_one,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using he
  have hin : Subgroup.inclusion hN a = 1 := by
    apply B.rotationCoordinates_injective
    rw [map_one]
    funext t
    change B.rotationCoordinates k t = 1
    have htwo : ∀ i j t : Fin 2, i ≠ j → t = i ∨ t = j := by decide
    have ht := htwo i j t hj.symm
    exact ht.elim (fun h => h ▸ hi) (fun h => h ▸ hk)
  exact ha (Subgroup.inclusion_injective hN (hin.trans ((Subgroup.inclusion hN).map_one).symm))

/-- The existence of a normal ternary line forces the signed image into the
four-element subgroup of equal signs. -/
theorem signed_range_le_diagonal_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) :
    B.signed.range ≤ twoTripleDiagonalSigns.range := by
  let : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [h3]; decide)
  obtain ⟨a,ha⟩ := exists_ne (1 : N)
  let k := Subgroup.inclusion hN a
  rintro _ ⟨g,rfl⟩
  let v : Fin 2 → Perm (Fin 3) := fun i => (B.rotationCoordinates k i).val
  let c := (B.ρ g).left
  have hv (i : Fin 2) : v i ≠ 1 ∧ Equiv.Perm.sign (v i) = 1 :=
    ⟨fun h => B.coordinates_nontrivial_of_invariant_line N hN h3 a ha i (Subtype.ext h),
      (B.rotationCoordinates k i).property⟩
  have hc : conjugatedRotationPair c v (B.ρ g).right = v ∨
      conjugatedRotationPair c v (B.ρ g).right = fun i => (v i)⁻¹ := by
    rcases B.line_conjugation_cases N hN h3 a ha g with h | h
    · left
      funext i
      have hi := B.rotationCoordinates_conj_val g k i
      change (B.rotationCoordinates (MulAut.conjNormal g k) i).val =
        conjugatedRotationPair c v (B.ρ g).right i at hi
      rw [show MulAut.conjNormal g k = k from h] at hi
      exact hi.symm
    · right
      funext i
      have hi := B.rotationCoordinates_conj_val g k i
      change (B.rotationCoordinates (MulAut.conjNormal g k) i).val =
        conjugatedRotationPair c v (B.ρ g).right i at hi
      rw [show MulAut.conjNormal g k = k⁻¹ from h,map_inv] at hi
      exact hi.symm
  have hsign := same_sign_of_line_test v c (B.ρ g).right hv hc
  refine ⟨(Equiv.Perm.sign (c 0),(B.ρ g).right),?_⟩
  apply SemidirectProduct.ext
  · funext i
    change Equiv.Perm.sign (c 0) = Equiv.Perm.sign (c i)
    fin_cases i
    · rfl
    · exact hsign
  · rfl

theorem card_signed_range_le_four_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) :
    Nat.card B.signed.range ≤ 4 := by
  rw [← card_twoTripleDiagonalSigns_range]
  exact Nat.card_le_card_of_injective (Subgroup.inclusion (B.signed_range_le_diagonal_of_invariant_line N hN h3))
    (Subgroup.inclusion_injective _)

/-- The signed image of a ternary line has exponent at most two. -/
theorem signed_range_square_eq_one_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) (q : B.signed.range) : q ^ 2 = 1 := by
  obtain ⟨p,hp⟩ := B.signed_range_le_diagonal_of_invariant_line N hN h3 q.property
  have hpow : p ^ 2 = 1 := by
    apply Prod.ext
    · change p.1 ^ 2 = 1
      simpa only [Nat.card_eq_fintype_card,Fintype.card_units_int] using (pow_card_eq_one' (x := p.1))
    · change p.2 ^ 2 = 1
      simpa only [Nat.card_perm,Nat.card_fin,show (2 : ℕ).factorial = 2 by decide] using
        (pow_card_eq_one' (x := p.2))
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_one,← hp,← map_pow,hpow,map_one]

private theorem odd_conjugation_inverts_rotation :
    ∀ a b : Perm (Fin 3), Equiv.Perm.sign a = -1 → Equiv.Perm.sign b = 1 →
      a*b*a⁻¹ = b⁻¹ := by decide

/-- The full four-element signed image realizes simultaneous inversion of
the two ternary coordinates. -/
theorem exists_inverting_element_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) (h4 : Nat.card B.signed.range = 4) :
    ∃ g : U, ∀ a : B.rotations, MulAut.conjNormal g a = a⁻¹ := by
  have hle := B.signed_range_le_diagonal_of_invariant_line N hN h3
  have he : B.signed.range = twoTripleDiagonalSigns.range :=
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [h4,card_twoTripleDiagonalSigns_range])
  have hm : twoTripleDiagonalSigns (-1,1) ∈ B.signed.range :=
    he.symm ▸ ⟨(-1,1),rfl⟩
  obtain ⟨g,hg⟩ := hm
  have hright : (B.ρ g).right = 1 :=
    congrArg (fun p : TwoTripleSignedWreath => p.right) hg
  have hleft (i : Fin 2) : Equiv.Perm.sign ((B.ρ g).left i) = -1 :=
    congrArg (fun p : TwoTripleSignedWreath => p.left i) hg
  refine ⟨g,fun a => B.rotationCoordinates_injective (funext fun i => ?_)⟩
  apply Subtype.ext
  rw [B.rotationCoordinates_conj_val g a i,hright,inv_one,one_smul,map_inv]
  exact odd_conjugation_inverts_rotation _ _ (hleft i) (B.rotationCoordinates a i).property

end TwoTripleWreathChart
end Erdos1162

/-- info: 'Erdos1162.TwoTripleWreathChart.signed_range_le_diagonal_of_invariant_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TwoTripleWreathChart.signed_range_le_diagonal_of_invariant_line

/-- info: 'Erdos1162.TwoTripleWreathChart.exists_inverting_element_of_invariant_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TwoTripleWreathChart.exists_inverting_element_of_invariant_line
