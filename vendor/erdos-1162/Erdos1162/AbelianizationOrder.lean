module

public import Erdos1162.PGroupAbelianQuotient
public import Erdos1162.TransitiveNilpotentSplitting
import Erdos1162.NilpotentLift

/-! The order of the abelianization of a permutation group.

Let `G` be a finite group acting faithfully on a finite set `Y` of `n` points. Then
`|G / [G, G]|³ ≤ 3ⁿ`, and more generally `|A|³ ≤ 3ⁿ` for every surjective homomorphism `G → A`
onto a commutative group. A subgroup `E ≤ G` minimal among those mapping onto `A` is nilpotent,
and it acts faithfully on `Y`. For a nilpotent group the bound follows by induction on `n`. An
intransitive action splits into the actions on an invariant subset and on its complement, as for
`p`-groups. A `p`-group has `|A| ≤ p^⌊n/p⌋`, and `p³ ≤ 3^p`. Otherwise the transitive group
`E` is a product `P × O` of nontrivial groups of coprime orders acting faithfully on coset spaces
of sizes `a, b ≥ 2` with `a b = n`; the images of `P` and `O` generate `A`, and `a + b ≤ a b`. -/

public section

namespace Erdos1162

open MulAction

universe v w

/-- The `p`-group bound fits under the ternary bound: `(p^⌊n/p⌋)³ ≤ 3ⁿ` for all natural numbers
`p` and `n`, because `p³ ≤ 3^p`. -/
private theorem prime_power_bound_fits_ternary (p n : ℕ) : (p ^ (n / p)) ^ 3 ≤ 3 ^ n := by
  -- First `p³ ≤ 3^p`.
  have hp3 : p ^ 3 ≤ 3 ^ p := by
    rcases (show p < 3 ∨ 3 ≤ p by omega) with hp | hp
    · interval_cases p <;> norm_num
    · induction p, hp using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h₁ : m ^ 2 * 3 ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hm
        have h₂ : m * 3 ≤ m * m := Nat.mul_le_mul_left _ hm
        have h₃ : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by nlinarith
        rw [pow_succ 3 m]
        linarith
  calc (p ^ (n / p)) ^ 3 = (p ^ 3) ^ (n / p) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (3 ^ p) ^ (n / p) := Nat.pow_le_pow_left hp3 _
    _ = 3 ^ (p * (n / p)) := by rw [← pow_mul]
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)

/-- A nontrivial group acting faithfully on a finite set moves some point, so the set has at
least two points. -/
private theorem one_lt_card_of_faithfulSMul {G Z : Type*} [Group G] [Nontrivial G] [MulAction G Z]
    [FaithfulSMul G Z] [Finite Z] : 1 < Nat.card Z := by
  by_contra h
  have : Subsingleton Z := Finite.card_le_one_iff_subsingleton.mp (not_lt.mp h)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (FaithfulSMul.eq_of_smul_eq_smul fun z : Z => Subsingleton.elim _ _)

/-- The cube bound for abelian quotients of nilpotent groups, for a group and a set in one
universe, by induction on the number `n` of points. -/
private theorem card_pow_three_le_aux (n : ℕ) :
    ∀ (Y E : Type v) [Finite Y] [Group E] [Group.IsNilpotent E] [MulAction E Y]
      [FaithfulSMul E Y], Nat.card Y = n → ∀ (A : Type w) [Group A] [IsMulCommutative A]
        (φ : E →* A), Function.Surjective φ → Nat.card A ^ 3 ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y E _ _ _ _ _ hn A _ _ φ hφ
  subst hn
  have : Finite E := Finite.of_injective _ (toInducedGroup_injective (G := E) (Y := Y))
  have : Finite A := Finite.of_surjective φ hφ
  by_cases htr : IsPretransitive E Y
  swap
  · -- An intransitive action splits into the actions on `Y₁` and on its complement.
    obtain ⟨Y₁, hY₁, hY₂⟩ := exists_subMulAction_of_not_isPretransitive htr
    obtain ⟨χ, hχ, -⟩ :=
      exists_surjective_comp_eq_mk'_comp (toInducedGroup E Y₁) toInducedGroup_surjective φ hφ
    have : Group.IsNilpotent (inducedGroup E Y₁) :=
      Group.nilpotent_of_surjective _ toInducedGroup_surjective
    have hK : Nat.card ((restrictionKernel E Y₁).map φ) ^ 3 ≤ 3 ^ Nat.card ↥Y₁ᶜ :=
      ih _ (card_compl_lt_card_of_nonempty Y₁) ↥Y₁ᶜ (restrictionKernel E Y₁) rfl _
        (φ.subgroupMap _) (φ.subgroupMap_surjective _)
    have hQ : Nat.card (A ⧸ (restrictionKernel E Y₁).map φ) ^ 3 ≤ 3 ^ Nat.card Y₁ :=
      ih _ (card_lt_card_of_nonempty_compl Y₁) Y₁ (inducedGroup E Y₁) rfl _ χ hχ
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ((restrictionKernel E Y₁).map φ),
      mul_pow, ← card_add_card_compl Y₁, pow_add]
    exact Nat.mul_le_mul hQ hK
  rcases subsingleton_or_nontrivial E with _ | _
  · -- A trivial group has only the trivial abelian quotient.
    have : Subsingleton A := hφ.subsingleton
    rw [Nat.card_of_subsingleton (1 : A), one_pow]
    exact Nat.one_le_pow _ _ (by norm_num)
  rcases isPGroup_or_exists_mulEquiv_prod E with ⟨p, hp, -, hpE⟩ | ⟨P, O, _, _, hPO, ⟨e⟩⟩
  · -- A `p`-group: `|A| ≤ p^⌊n/p⌋` and `p³ ≤ 3^p`.
    have : Fact p.Prime := ⟨hp⟩
    exact (Nat.pow_le_pow_left (card_le_pow_of_isPGroup_of_surjective hpE φ hφ) 3).trans
      (prime_power_bound_fits_ternary p _)
  -- `E ≅ P × O` with nontrivial factors of coprime orders, acting faithfully on `a` and `b`
  -- points with `a b = n` and `a, b ≥ 2`.
  have : Nonempty Y := Finite.one_lt_card_iff_nontrivial.mp
    (one_lt_card_of_faithfulSMul (G := E)) |>.to_nonempty
  obtain ⟨HP, HO, _, _, hcard⟩ := exists_faithfulSMul_quotient_of_mulEquiv_prod (Y := Y) e hPO
  have ha : 1 < Nat.card (P ⧸ HP) := one_lt_card_of_faithfulSMul (G := P)
  have hb : 1 < Nat.card (O ⧸ HO) := one_lt_card_of_faithfulSMul (G := O)
  -- The images of the two factors in `A`.
  let φP : P →* A := φ.comp (e.symm.toMonoidHom.comp (MonoidHom.inl P O))
  let φO : O →* A := φ.comp (e.symm.toMonoidHom.comp (MonoidHom.inr P O))
  have hPb : Nat.card φP.range ^ 3 ≤ 3 ^ Nat.card (P ⧸ HP) :=
    ih _ (by rw [← hcard]; nlinarith) (P ⧸ HP) P rfl _ φP.rangeRestrict
      φP.rangeRestrict_surjective
  have hOb : Nat.card φO.range ^ 3 ≤ 3 ^ Nat.card (O ⧸ HO) :=
    ih _ (by rw [← hcard]; nlinarith) (O ⧸ HO) O rfl _ φO.rangeRestrict
      φO.rangeRestrict_surjective
  -- Every element of `A` is a product of an element of `φ(P)` and an element of `φ(O)`.
  have hA : Nat.card A ≤ Nat.card φP.range * Nat.card φO.range := by
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_surjective (fun x : φP.range × φO.range => (x.1 : A) * x.2)
      fun a => ?_
    obtain ⟨g, rfl⟩ := hφ a
    refine ⟨(φP.rangeRestrict (e g).1, φO.rangeRestrict (e g).2), ?_⟩
    have hg : MonoidHom.inl P O (e g).1 * MonoidHom.inr P O (e g).2 = e g := by
      ext <;> simp
    show φ (e.symm (MonoidHom.inl P O (e g).1)) * φ (e.symm (MonoidHom.inr P O (e g).2)) = φ g
    rw [← map_mul, ← map_mul, hg, MulEquiv.symm_apply_apply]
  calc Nat.card A ^ 3 ≤ (Nat.card φP.range * Nat.card φO.range) ^ 3 := Nat.pow_le_pow_left hA 3
    _ = Nat.card φP.range ^ 3 * Nat.card φO.range ^ 3 := mul_pow _ _ _
    _ ≤ 3 ^ Nat.card (P ⧸ HP) * 3 ^ Nat.card (O ⧸ HO) := Nat.mul_le_mul hPb hOb
    _ = 3 ^ (Nat.card (P ⧸ HP) + Nat.card (O ⧸ HO)) := (pow_add _ _ _).symm
    _ ≤ 3 ^ Nat.card Y := Nat.pow_le_pow_right (by norm_num) (by rw [← hcard]; nlinarith)

/-- **Abelian quotients of permutation groups.** Let `G` be a group acting faithfully on a finite
set `Y` of `n` points. Then every surjective homomorphism `φ : G → A` onto a commutative group
has `|A|³ ≤ 3ⁿ`, with `Nat.card` as the cardinality. -/
theorem card_pow_three_le_three_pow_of_surjective {G Y A : Type*} [Group G] [MulAction G Y]
    [Finite Y] [FaithfulSMul G Y] [Group A] [IsMulCommutative A] (φ : G →* A)
    (hφ : Function.Surjective φ) : Nat.card A ^ 3 ≤ 3 ^ Nat.card Y := by
  have : Finite G := Finite.of_injective _ (toInducedGroup_injective (G := G) (Y := Y))
  -- A nilpotent subgroup `E ≤ G` maps onto `A`.
  obtain ⟨E, hE, hEA⟩ := exists_nilpotent_lift φ hφ ⊤
  have hφE : Function.Surjective (φ.comp E.subtype) := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.range_subtype, hEA]
  -- The group induced by `E` on `Y` is nilpotent and isomorphic to `E`.
  let e : E ≃* inducedGroup E Y :=
    MulEquiv.ofBijective _ ⟨toInducedGroup_injective, toInducedGroup_surjective⟩
  have : Group.IsNilpotent (inducedGroup E Y) :=
    Group.nilpotent_of_surjective _ toInducedGroup_surjective
  exact card_pow_three_le_aux _ Y (inducedGroup E Y) rfl A
    ((φ.comp E.subtype).comp e.symm.toMonoidHom) (hφE.comp e.symm.surjective)

/-- **The abelianization of a permutation group.** Let `G` be a group acting faithfully on a
finite set `Y` of `n` points. Then `|G / [G, G]|³ ≤ 3ⁿ`, that is `|G / [G, G]| ≤ 3^(n/3)` with
the real exponent `n/3`. -/
theorem card_abelianization_pow_three_le_three_pow {G Y : Type*} [Group G] [MulAction G Y]
    [Finite Y] [FaithfulSMul G Y] : Nat.card (Abelianization G) ^ 3 ≤ 3 ^ Nat.card Y :=
  card_pow_three_le_three_pow_of_surjective Abelianization.of QuotientGroup.mk_surjective

end Erdos1162
