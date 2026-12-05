module

public import Erdos1162.CoprimeProductSubgroups
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index

/-! Orbits of a product of two groups of coprime orders.

Let `A × B` act on a set `Y` and let `y ∈ Y`. Write `S_y` for the stabilizer of `y` and
`S_A = π_A(S_y)`, `S_B = π_B(S_y)` for its projections. The coset-pair map
`θ_y : (A × B) • y → A ⧸ S_A × B ⧸ S_B` sends `(a, b) • y` to `(a S_A, b S_B)`; it is well defined
and equivariant for all groups. When `A` and `B` have coprime orders, `S_y = S_A × S_B`, so `θ_y`
is a bijection and the orbit of `y` has `[A : S_A] * [B : S_B]` elements. For a transitive action
this is the number of points, and a faithful transitive action gives faithful actions of `A` on
`A ⧸ S_A` and of `B` on `B ⧸ S_B`. -/

@[expose] public section

namespace Erdos1162

open MulAction Subgroup

variable {A B Y : Type*} [Group A] [Group B] [MulAction (A × B) Y]

variable (A B) in
/-- The coset-pair map `θ_y` from the orbit of `y` under `A × B` to `A ⧸ S_A × B ⧸ S_B`, where
`S_A` and `S_B` are the projections of the stabilizer `S_y` of `y` to `A` and to `B`. It sends
`(a, b) • y` to `(a S_A, b S_B)`. -/
noncomputable def cosetPairMap (y : Y) :
    orbit (A × B) y →
      (A ⧸ (stabilizer (A × B) y).map (MonoidHom.fst A B)) ×
        (B ⧸ (stabilizer (A × B) y).map (MonoidHom.snd A B)) :=
  fun z => (orbitEquivQuotientStabilizer (A × B) y z).liftOn'
    (fun g => ((g.1 : A ⧸ (stabilizer (A × B) y).map (MonoidHom.fst A B)),
      (g.2 : B ⧸ (stabilizer (A × B) y).map (MonoidHom.snd A B))))
    fun g g' hg => by
      rw [QuotientGroup.leftRel_apply] at hg
      exact Prod.ext (QuotientGroup.eq.mpr ⟨g⁻¹ * g', hg, rfl⟩)
        (QuotientGroup.eq.mpr ⟨g⁻¹ * g', hg, rfl⟩)

/-- The coset-pair map sends `g • y` to `(g.1 S_A, g.2 S_B)`. -/
@[simp]
theorem cosetPairMap_mk_smul (y : Y) (g : A × B) :
    cosetPairMap A B y ⟨g • y, mem_orbit y g⟩ = ((g.1 : A ⧸ _), (g.2 : B ⧸ _)) := by
  have hg : orbitEquivQuotientStabilizer (A × B) y ⟨g • y, mem_orbit y g⟩ = g :=
    (Equiv.eq_symm_apply _).mp (Subtype.ext rfl)
  simp only [cosetPairMap, hg]
  rfl

/-- The coset-pair map is equivariant: `θ_y (g • z) = (g.1 • θ_y(z).1, g.2 • θ_y(z).2)`. -/
theorem cosetPairMap_smul (y : Y) (g : A × B) (z : orbit (A × B) y) :
    cosetPairMap A B y (g • z) =
      (g.1 • (cosetPairMap A B y z).1, g.2 • (cosetPairMap A B y z).2) := by
  -- The orbit-stabilizer bijection commutes with the actions of `A × B`.
  have hsymm : ∀ q : (A × B) ⧸ stabilizer (A × B) y,
      (orbitEquivQuotientStabilizer (A × B) y).symm (g • q) =
        g • (orbitEquivQuotientStabilizer (A × B) y).symm q := fun q =>
    QuotientGroup.induction_on q fun k => Subtype.ext (mul_smul g k y)
  have hz : orbitEquivQuotientStabilizer (A × B) y (g • z) =
      g • orbitEquivQuotientStabilizer (A × B) y z := by
    rw [← Equiv.eq_symm_apply, hsymm, Equiv.symm_apply_apply]
  -- Compute both sides on a representative of the coset of `z`.
  simp only [cosetPairMap]
  rw [hz]
  generalize orbitEquivQuotientStabilizer (A × B) y z = q
  exact QuotientGroup.induction_on q fun k => rfl

/-- For groups `A` and `B` of coprime orders, the stabilizer `S_y` of `y` in `A × B` is the
product `S_A × S_B` of its projections. -/
theorem stabilizer_eq_prod_of_coprime (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    stabilizer (A × B) y =
      ((stabilizer (A × B) y).map (MonoidHom.fst A B)).prod
        ((stabilizer (A × B) y).map (MonoidHom.snd A B)) :=
  (prod_map_fst_map_snd_eq_of_coprime h _).symm

/-- For groups `A` and `B` of coprime orders, the coset-pair map `θ_y` is a bijection from the
orbit of `y` onto `A ⧸ S_A × B ⧸ S_B`. -/
theorem cosetPairMap_bijective (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    Function.Bijective (cosetPairMap A B y) := by
  constructor
  · rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩ hgg'
    rw [cosetPairMap_mk_smul, cosetPairMap_mk_smul] at hgg'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hgg'
    rw [QuotientGroup.eq] at h₁ h₂
    -- `g⁻¹ * g'` lies in `S_A × S_B = S_y`.
    have hmem : g⁻¹ * g' ∈ stabilizer (A × B) y := by
      rw [stabilizer_eq_prod_of_coprime h y]
      exact mem_prod.mpr ⟨h₁, h₂⟩
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hmem
    exact Subtype.ext hmem.symm
  · rintro ⟨qa, qb⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective qa
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
    exact ⟨⟨(a, b) • y, mem_orbit y (a, b)⟩, cosetPairMap_mk_smul y (a, b)⟩

/-- For groups `A` and `B` of coprime orders, the orbit of `y` under `A × B` has
`[A : S_A] * [B : S_B]` elements. -/
theorem card_orbit_eq_index_mul_index_of_coprime (h : (Nat.card A).Coprime (Nat.card B))
    (y : Y) :
    Nat.card (orbit (A × B) y) =
      ((stabilizer (A × B) y).map (MonoidHom.fst A B)).index *
        ((stabilizer (A × B) y).map (MonoidHom.snd A B)).index := by
  rw [Nat.card_congr (Equiv.ofBijective _ (cosetPairMap_bijective h y)), Nat.card_prod]
  rfl

/-- For groups `A` and `B` of coprime orders acting transitively on `Y`, the indices of the
projections `S_A` and `S_B` of the stabilizer of `y` multiply to the number of points of `Y`. -/
theorem index_mul_index_eq_card_of_coprime [IsPretransitive (A × B) Y]
    (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    ((stabilizer (A × B) y).map (MonoidHom.fst A B)).index *
        ((stabilizer (A × B) y).map (MonoidHom.snd A B)).index = Nat.card Y := by
  rw [← card_orbit_eq_index_mul_index_of_coprime h y, orbit_eq_univ, Nat.card_univ]

/-- For groups `A` and `B` of coprime orders acting faithfully and transitively on `Y`, the group
`A` acts faithfully on `A ⧸ S_A`. -/
theorem faithfulSMul_quotient_map_fst_of_coprime [IsPretransitive (A × B) Y]
    [FaithfulSMul (A × B) Y] (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    FaithfulSMul A (A ⧸ (stabilizer (A × B) y).map (MonoidHom.fst A B)) := by
  refine ⟨fun {c₁ c₂} hc => ?_⟩
  -- The elements `(c₁, 1)` and `(c₂, 1)` act alike on every point `g • y` of `Y`.
  have hY : ∀ z : Y, ((c₁, 1) : A × B) • z = ((c₂, 1) : A × B) • z := by
    intro z
    obtain ⟨g, rfl⟩ := exists_smul_eq (A × B) y z
    have he : cosetPairMap A B y ⟨((c₁, 1) * g) • y, mem_orbit y _⟩ =
        cosetPairMap A B y ⟨((c₂, 1) * g) • y, mem_orbit y _⟩ := by
      rw [cosetPairMap_mk_smul, cosetPairMap_mk_smul]
      exact Prod.ext (hc (g.1 : A ⧸ _)) rfl
    rw [← mul_smul, ← mul_smul]
    exact congrArg Subtype.val ((cosetPairMap_bijective h y).1 he)
  exact congrArg Prod.fst (eq_of_smul_eq_smul hY)

/-- For groups `A` and `B` of coprime orders acting faithfully and transitively on `Y`, the group
`B` acts faithfully on `B ⧸ S_B`. -/
theorem faithfulSMul_quotient_map_snd_of_coprime [IsPretransitive (A × B) Y]
    [FaithfulSMul (A × B) Y] (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    FaithfulSMul B (B ⧸ (stabilizer (A × B) y).map (MonoidHom.snd A B)) := by
  refine ⟨fun {c₁ c₂} hc => ?_⟩
  -- The elements `(1, c₁)` and `(1, c₂)` act alike on every point `g • y` of `Y`.
  have hY : ∀ z : Y, ((1, c₁) : A × B) • z = ((1, c₂) : A × B) • z := by
    intro z
    obtain ⟨g, rfl⟩ := exists_smul_eq (A × B) y z
    have he : cosetPairMap A B y ⟨((1, c₁) * g) • y, mem_orbit y _⟩ =
        cosetPairMap A B y ⟨((1, c₂) * g) • y, mem_orbit y _⟩ := by
      rw [cosetPairMap_mk_smul, cosetPairMap_mk_smul]
      exact Prod.ext rfl (hc (g.2 : B ⧸ _))
    rw [← mul_smul, ← mul_smul]
    exact congrArg Subtype.val ((cosetPairMap_bijective h y).1 he)
  exact congrArg Prod.snd (eq_of_smul_eq_smul hY)

end Erdos1162
