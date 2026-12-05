module

public import Erdos1162.SylowDoubleCosetCount
public import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! Mackey coordinates of a coinduced representation.

For subgroups `H, P ≤ G` and `x ∈ G`, the intersection subgroup `P_x = P ∩ x⁻¹ H x` is the
stabilizer in `P` of the coset `x⁻¹ H`, and conjugation by `x` maps it to `H`. Restricting
a representation of `H` along this conjugation gives the twisted fibre, and the Mackey
coordinate `μ_x(f)(l) = f(x l)` maps the coinduced representation, restricted to `P`, to
the representation of `P` coinduced from the twisted fibre. Mackey coordinates at
representatives of the double cosets `H \ G / P` separate the coinduced representation,
and the indices `[P : P_x]` are the sizes of the `P`-orbits on `G ⧸ H`. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

variable {G : Type*} [Group G]

/-- The intersection subgroup `P_x = P ∩ x⁻¹ H x`, as a subgroup of `P`: the elements
`l ∈ P` with `x l x⁻¹ ∈ H`. -/
def intersectionSubgroup (H P : Subgroup G) (x : G) : Subgroup P :=
  H.comap ((MulAut.conj x).toMonoidHom.comp P.subtype)

/-- An element `l ∈ P` lies in `P_x` exactly when `x l x⁻¹ ∈ H`. -/
theorem mem_intersectionSubgroup {H P : Subgroup G} {x : G} {l : P} :
    l ∈ intersectionSubgroup H P x ↔ x * l * x⁻¹ ∈ H :=
  Iff.rfl

/-- As a subgroup of `G`, the intersection subgroup `P_x` is `P ∩ x⁻¹ H x`. -/
theorem map_subtype_intersectionSubgroup (H P : Subgroup G) (x : G) :
    (intersectionSubgroup H P x).map P.subtype = P ⊓ H.map (MulAut.conj x⁻¹).toMonoidHom := by
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.2, x * l * x⁻¹, mem_intersectionSubgroup.mp hl, by group⟩
  · rintro ⟨hg, h, hh, rfl⟩
    exact ⟨⟨_, hg⟩, mem_intersectionSubgroup.mpr (by simpa [mul_assoc] using hh), rfl⟩

/-- The intersection subgroup `P_x` is the stabilizer in `P` of the coset `x⁻¹ H`. -/
theorem intersectionSubgroup_eq_stabilizer (H P : Subgroup G) (x : G) :
    intersectionSubgroup H P x = MulAction.stabilizer P ((x⁻¹ : G) : G ⧸ H) := by
  ext l
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul,
    QuotientGroup.eq, mem_intersectionSubgroup, ← inv_mem_iff]
  simp [mul_assoc]

/-- The conjugation `c_x : P_x → H`, `l ↦ x l x⁻¹`. -/
def intersectionSubgroupConj (H P : Subgroup G) (x : G) : intersectionSubgroup H P x →* H :=
  ((MulAut.conj x).toMonoidHom.comp P.subtype).subgroupComap H

/-- The value formula of the conjugation: `c_x(l) = x l x⁻¹`. -/
@[simp]
theorem coe_intersectionSubgroupConj_apply {H P : Subgroup G} {x : G}
    (l : intersectionSubgroup H P x) : (intersectionSubgroupConj H P x l : G) = x * l * x⁻¹ :=
  rfl

section Coinduced

variable {k : Type*} {W : Type*} [CommRing k] [AddCommGroup W] [Module k W]

/-- The twisted fibre `W^x`: a representation `σ` of `H` restricted along the conjugation
`c_x : P_x → H`. -/
def twistedFibre (H P : Subgroup G) (x : G) (σ : Representation k H W) :
    Representation k (intersectionSubgroup H P x) W :=
  σ.comp (intersectionSubgroupConj H P x)

/-- An element `l` of `P_x` acts on the twisted fibre as `c_x(l)` acts on `W`. -/
@[simp]
theorem twistedFibre_apply {H P : Subgroup G} {x : G} (σ : Representation k H W)
    (l : intersectionSubgroup H P x) :
    twistedFibre H P x σ l = σ (intersectionSubgroupConj H P x l) :=
  rfl

/-- The Mackey coordinate `μ_x : Coind_H^G W → Coind_{P_x}^P W^x`, `μ_x(f)(l) = f(x l)`,
an intertwining map of representations of `P`. -/
def mackeyCoordinate (H P : Subgroup G) (x : G) (σ : Representation k H W) :
    Representation.IntertwiningMap ((Representation.coind H.subtype σ).comp P.subtype)
      (Representation.coind (intersectionSubgroup H P x).subtype (twistedFibre H P x σ)) :=
  -- read `f` along the translate `x P`; the result is equivariant for `P_x` acting through `c_x`
  (LinearMap.codRestrict
      (Representation.coindV (intersectionSubgroup H P x).subtype (twistedFibre H P x σ))
      (LinearMap.funLeft k W (fun l : P => x * l) ∘ₗ (Representation.coindV H.subtype σ).subtype)
      fun f => (Representation.mem_coindV _ _ _).mpr fun u l => by
        change f.1 (x * (((u : P) * l : P) : G)) =
          σ (intersectionSubgroupConj H P x u) (f.1 (x * l))
        rw [← (Representation.mem_coindV _ _ _).mp f.2]
        simp only [Subgroup.coe_mul, Subgroup.coe_subtype, coe_intersectionSubgroupConj_apply]
        group).intertwiningMap_of_isIntertwiningMap _ _
    fun g f => Subtype.ext <| funext fun l => congrArg f.1 (mul_assoc x l g)

/-- The value formula of the Mackey coordinate: `μ_x(f)(l) = f(x l)`. -/
@[simp]
theorem mackeyCoordinate_apply {H P : Subgroup G} {x : G} {σ : Representation k H W}
    (f : Representation.coindV H.subtype σ) (l : P) :
    (mackeyCoordinate H P x σ f).1 l = f.1 (x * l) :=
  rfl

/-- Mackey coordinates at representatives `x Δ` of the double cosets `H \ G / P` separate the
coinduced representation. -/
theorem mackeyCoordinate_injective (H P : Subgroup G) (σ : Representation k H W)
    {x : DoubleCoset.Quotient (H : Set G) (P : Set G) → G}
    (hx : ∀ Δ, DoubleCoset.mk H P (x Δ) = Δ) :
    Function.Injective fun f : Representation.coindV H.subtype σ =>
      fun Δ => mackeyCoordinate H P (x Δ) σ f := by
  intro f f' hff'
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨h, hh, l, hl, hg⟩ := DoubleCoset.eq.mp (hx (DoubleCoset.mk H P g))
  have hΔ : mackeyCoordinate H P (x (DoubleCoset.mk H P g)) σ f =
      mackeyCoordinate H P (x (DoubleCoset.mk H P g)) σ f' :=
    congrFun hff' (DoubleCoset.mk H P g)
  have hcoord := congrFun (Subtype.ext_iff.mp hΔ) ⟨l, hl⟩
  simp only [mackeyCoordinate_apply] at hcoord
  have hf := (Representation.mem_coindV _ _ _).mp f.2 ⟨h, hh⟩ (x (DoubleCoset.mk H P g) * l)
  have hf' := (Representation.mem_coindV _ _ _).mp f'.2 ⟨h, hh⟩ (x (DoubleCoset.mk H P g) * l)
  simp only [Subgroup.coe_subtype] at hf hf'
  rw [hg, mul_assoc, hf, hf', hcoord]

/-- A vector of the coinduced representation whose Mackey coordinates at representatives of
the double cosets `H \ G / P` all vanish is zero. -/
theorem eq_zero_of_forall_mackeyCoordinate_eq_zero (H P : Subgroup G) (σ : Representation k H W)
    {x : DoubleCoset.Quotient (H : Set G) (P : Set G) → G}
    (hx : ∀ Δ, DoubleCoset.mk H P (x Δ) = Δ) (f : Representation.coindV H.subtype σ)
    (hf : ∀ Δ, mackeyCoordinate H P (x Δ) σ f = 0) : f = 0 :=
  mackeyCoordinate_injective H P σ hx (funext fun Δ => (hf Δ).trans (map_zero _).symm)

end Coinduced

/-- Orbit–stabilizer for the intersection subgroup: the cosets of `P_x` in `P` correspond to
the points of the `P`-orbit of `x⁻¹ H` in `G ⧸ H`. -/
noncomputable def quotientIntersectionSubgroupEquivOrbit (H P : Subgroup G) (x : G) :
    P ⧸ intersectionSubgroup H P x ≃ MulAction.orbit P ((x⁻¹ : G) : G ⧸ H) :=
  (Subgroup.quotientEquivOfEq (intersectionSubgroup_eq_stabilizer H P x)).trans
    (MulAction.orbitEquivQuotientStabilizer P _).symm

/-- The index `[P : P_x]` is the size of the `P`-orbit of `x⁻¹ H` in `G ⧸ H`. -/
theorem index_intersectionSubgroup (H P : Subgroup G) (x : G) :
    (intersectionSubgroup H P x).index = Nat.card (MulAction.orbit P ((x⁻¹ : G) : G ⧸ H)) :=
  Nat.card_congr (quotientIntersectionSubgroupEquivOrbit H P x)

/-- The orbit attached to a double coset `Δ` is the orbit of `x⁻¹ H` for every `x ∈ Δ`. -/
theorem doubleCosetQuotientEquivOrbits_eq_of_mk_eq (H P : Subgroup G)
    {Δ : DoubleCoset.Quotient (H : Set G) (P : Set G)} {x : G} (hx : DoubleCoset.mk H P x = Δ) :
    doubleCosetQuotientEquivOrbits H P Δ = Quotient.mk'' ((x⁻¹ : G) : G ⧸ H) := by
  rw [← hx, doubleCosetQuotientEquivOrbits_mk]

/-- For a finite group, the indices `[P : P_x]` at representatives `x Δ` of the double cosets
`H \ G / P` add up to the index of `H`. -/
theorem sum_index_intersectionSubgroup [Finite G] (H P : Subgroup G)
    [Fintype (DoubleCoset.Quotient (H : Set G) (P : Set G))]
    {x : DoubleCoset.Quotient (H : Set G) (P : Set G) → G}
    (hx : ∀ Δ, DoubleCoset.mk H P (x Δ) = Δ) :
    ∑ Δ, (intersectionSubgroup H P (x Δ)).index = H.index := by
  -- the coset `g H` lies over the double coset `H g⁻¹ P`
  let over : G ⧸ H → DoubleCoset.Quotient (H : Set G) (P : Set G) :=
    Quotient.lift (fun g : G => DoubleCoset.mk H P g⁻¹) fun g g' hgg' =>
      DoubleCoset.eq.mpr ⟨g'⁻¹ * g, by simpa using H.inv_mem (QuotientGroup.leftRel_apply.mp hgg'),
        1, P.one_mem, by group⟩
  -- the cosets over `Δ` are the `P`-orbit of `x_Δ⁻¹ H`, which has `[P : P_{x_Δ}]` points
  have hfibre (Δ : DoubleCoset.Quotient (H : Set G) (P : Set G)) (c : G ⧸ H) :
      over c = Δ ↔ c ∈ MulAction.orbit P (((x Δ)⁻¹ : G) : G ⧸ H) := by
    induction c using QuotientGroup.induction_on with | H g => ?_
    change DoubleCoset.mk H P g⁻¹ = Δ ↔ _
    conv_lhs => rw [← hx Δ, ← orbit_mk_inv_eq_iff, inv_inv]
    rw [Quotient.eq'', MulAction.orbitRel_apply]
  -- `G ⧸ H` is the disjoint union of the fibres
  calc ∑ Δ, (intersectionSubgroup H P (x Δ)).index
      = ∑ Δ, Nat.card {c : G ⧸ H // over c = Δ} := by
        refine Finset.sum_congr rfl fun Δ _ => ?_
        rw [index_intersectionSubgroup]
        exact (Nat.card_congr (Equiv.subtypeEquivRight (hfibre Δ))).symm
    _ = H.index := by
        rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv over), Subgroup.index]

/-- For a Sylow `p`-subgroup `S` of a finite group, `[S : S_x] = p ^ j` with `j` at least the
exponent of `p` in `[G : H]`. -/
theorem exists_index_intersectionSubgroup_eq_pow [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) (H : Subgroup G) (x : G) :
    ∃ j, (intersectionSubgroup H S x).index = p ^ j ∧ H.index.factorization p ≤ j := by
  -- the index divides the order of `S`, a power of `p`
  obtain ⟨n, hn⟩ := S.isPGroup'.exists_card_eq
  have hdvd : (intersectionSubgroup H S x).index ∣ p ^ n :=
    hn ▸ Subgroup.index_dvd_card _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  refine ⟨j, hj, ?_⟩
  -- the index is the size of an `S`-orbit on `G ⧸ H`
  have horbit : p ^ H.index.factorization p ∣ (intersectionSubgroup H S x).index := by
    rw [index_intersectionSubgroup]
    exact primePow_dvd_card_orbit_sylow S ((x⁻¹ : G) : G ⧸ H) (Nat.ordProj_dvd H.index p)
  rw [hj] at horbit
  exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp horbit

end Erdos1162
