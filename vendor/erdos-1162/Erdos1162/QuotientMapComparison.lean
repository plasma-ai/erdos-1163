module

public import Erdos1162.OrbitFibreMoment
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Comparing quotient-map counts

For groups `J` and `L`, the quotient-map set `Z_J(L)` is `OrbitQuotientMap J L`: the pairs of a
normal subgroup `N` of `L` and a surjective homomorphism `J → L ⧸ N`. This file compares these
counts for different targets.

* A surjection `R → P` makes every surjection `J → P` a quotient map onto `R`, at the kernel.
* For a central extension `π : R → P` with kernel of order at most two,
  `|Z_J(R)| ≤ ν(R) (1 + 2 ^ |P|) |Z_J(P × C₂)|`, where `ν(R)` is the number of normal subgroups
  of `R` and `C₂ = Multiplicative (ZMod 2)`. The map `(N, f) ↦ (π N, f mod π N)` from `Z_J(R)`
  to `Z_J(P)` has fibres of at most `ν(R) |Hom(J, C₂)|` elements, and at most `2 ^ |P|` pairs of
  a quotient map onto `P` and a homomorphism `J → C₂` give the same quotient map onto `P × C₂`.
-/

@[expose] public section

open Function

namespace Erdos1162

/-- The cyclic group of order two. -/
local notation "C₂" => Multiplicative (ZMod 2)

/-- Homomorphisms between finite monoids form a finite set. -/
private theorem finite_monoidHom {J A : Type*} [MulOneClass J] [MulOneClass A] [Finite J]
    [Finite A] : Finite (J →* A) :=
  .of_injective _ DFunLike.coe_injective

attribute [local instance] finite_monoidHom

/-- Quotient maps between finite groups form a finite set. -/
private theorem finite_orbitQuotientMap {J L : Type*} [Group J] [Group L] [Finite J] [Finite L] :
    Finite (OrbitQuotientMap J L) := by
  have (N : {N : Subgroup L // N.Normal}) :
      Finite (letI := N.2; {f : J →* L ⧸ N.1 // Surjective f}) := by
    have := N.2
    infer_instance
  infer_instance

attribute [local instance] finite_orbitQuotientMap

/-- `C₂` has two elements. -/
private theorem card_multiplicative_zmod_two : Nat.card C₂ = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- A map whose fibres have at most `m` elements has a domain of at most `m` times as many
elements as its finite codomain. -/
private theorem card_le_mul_card_of_fibre {A B : Type*} [Finite B] (F : A → B) (m : ℕ)
    (h : ∀ b, Nat.card {a // F a = b} ≤ m) : Nat.card A ≤ m * Nat.card B := by
  rcases finite_or_infinite A with hA | hA
  · -- Number the elements of each fibre by `Fin m`; the fibre and the number recover the element.
    let number (b : B) (a : {a // F a = b}) : Fin m :=
      Fin.castLE (h b) (Finite.equivFin {a // F a = b} a)
    have hnumber : Injective fun x : Σ b, {a // F a = b} => (x.1, number x.1 x.2) := by
      rintro ⟨b, x⟩ ⟨b', y⟩ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, hb⟩ := hxy
      have hxy : x = y := (Finite.equivFin _).injective (Fin.castLE_injective (h b) hb)
      rw [hxy]
    calc
      Nat.card A = Nat.card (Σ b, {a // F a = b}) :=
        Nat.card_congr (Equiv.sigmaFiberEquiv F).symm
      _ ≤ Nat.card (B × Fin m) := Nat.card_le_card_of_injective _ hnumber
      _ = m * Nat.card B := by rw [Nat.card_prod, Nat.card_fin, mul_comm]
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

/-- The quotient map onto `L ⧸ ker φ` given by a surjection `u : J → M`, through the isomorphism
`L ⧸ ker φ ≃* M` of a surjection `φ : L → M`. -/
private noncomputable def ofSurjective {J L M : Type*} [Group J] [Group L] [Group M]
    (φ : L →* M) (hφ : Surjective φ) (u : J →* M) (hu : Surjective u) : OrbitQuotientMap J L :=
  ⟨⟨φ.ker, inferInstance⟩,
    ⟨(QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom.comp u,
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.surjective.comp hu⟩⟩

/-- The relation `f j = l N` of a quotient map `(N, f)`. -/
private def graph {J L : Type*} [Group J] [Group L] (x : OrbitQuotientMap J L) (j : J) (l : L) :
    Prop :=
  x.2.1 j = (l : L ⧸ x.1.1)

/-- The quotient map of `ofSurjective φ hφ u hu` sends `j` to the class of `l` exactly when
`u j = φ l`. -/
private theorem graph_ofSurjective {J L M : Type*} [Group J] [Group L] [Group M] (φ : L →* M)
    (hφ : Surjective φ) (u : J →* M) (hu : Surjective u) (j : J) (l : L) :
    graph (ofSurjective φ hφ u hu) j l ↔ u j = φ l := by
  change (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (u j) = (l : L ⧸ φ.ker) ↔ _
  rw [MulEquiv.symm_apply_eq]
  rfl

/-- Over one surjection `φ`, the quotient map `ofSurjective φ hφ u hu` determines `u`. -/
private theorem eq_of_ofSurjective_eq {J L M : Type*} [Group J] [Group L] [Group M]
    {φ : L →* M} {hφ : Surjective φ} {u u' : J →* M} {hu : Surjective u} {hu' : Surjective u'}
    (h : ofSurjective φ hφ u hu = ofSurjective φ hφ u' hu') : u = u' := by
  ext j
  obtain ⟨l, hl⟩ := hφ (u j)
  have hg := (graph_ofSurjective φ hφ u hu j l).mpr hl.symm
  rw [h, graph_ofSurjective] at hg
  exact hl.symm.trans hg.symm

/-- Equal quotient maps built by `ofSurjective` have equal kernels. -/
private theorem ker_eq_of_ofSurjective_eq {J L M M' : Type*} [Group J] [Group L] [Group M]
    [Group M'] {φ : L →* M} {φ' : L →* M'} {hφ : Surjective φ} {hφ' : Surjective φ'}
    {u : J →* M} {u' : J →* M'} {hu : Surjective u} {hu' : Surjective u'}
    (h : ofSurjective φ hφ u hu = ofSurjective φ' hφ' u' hu') : φ.ker = φ'.ker :=
  congrArg (fun x : OrbitQuotientMap J L => x.1.1) h

/-- If `π : R → P` is a surjective homomorphism and `R` and `J` are finite, then there are at most
as many surjections `J → P` as quotient maps from `J` onto `R`. -/
theorem card_surjective_le_card_orbitQuotientMap {R P : Type*} [Group R] [Group P] [Finite R]
    {π : R →* P} (hπ : Surjective π) (J : Type*) [Group J] [Finite J] :
    Nat.card {f : J →* P // Surjective f} ≤ Nat.card (OrbitQuotientMap J R) :=
  Nat.card_le_card_of_injective (fun f => ofSurjective π hπ f.1 f.2)
    fun _ _ h => Subtype.ext (eq_of_ofSurjective_eq h)

/-- A group with at most two elements embeds into `C₂`. -/
private theorem exists_injective_zmod_two {K : Type*} [Group K] [Finite K]
    (h : Nat.card K ≤ 2) : ∃ ι : K →* C₂, Injective ι := by
  have h1 : 0 < Nat.card K := Nat.card_pos
  interval_cases hK : Nat.card K
  · have : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp hK.le
    exact ⟨1, injective_of_subsingleton _⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let e : K ≃* C₂ := mulEquivOfPrimeCardEq hK card_multiplicative_zmod_two
    exact ⟨e.toMonoidHom, e.injective⟩

/-- Two lifts of a homomorphism through a central extension `q` with kernel of order at most two
differ by a homomorphism into the kernel, so there are at most `|Hom(J, C₂)|` lifts. -/
private theorem card_lift_le {J A B : Type*} [Group J] [Group A] [Group B] [Finite J] [Finite A]
    (q : A →* B) (hc : q.ker ≤ Subgroup.center A) (h2 : Nat.card q.ker ≤ 2) (g : J →* B) :
    Nat.card {f : J →* A // q.comp f = g} ≤ Nat.card (J →* C₂) := by
  obtain ⟨ι, hι⟩ := exists_injective_zmod_two h2
  rcases isEmpty_or_nonempty {f : J →* A // q.comp f = g} with hempty | ⟨⟨f₀, hf₀⟩⟩
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  have hmem (f : {f : J →* A // q.comp f = g}) (j : J) : (f₀ j)⁻¹ * f.1 j ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hf₀,
      f.2, inv_mul_cancel]
  let difference (f : {f : J →* A // q.comp f = g}) : J →* q.ker :=
    MonoidHom.mk' (fun j => ⟨(f₀ j)⁻¹ * f.1 j, hmem f j⟩) fun j k => by
      apply Subtype.ext
      have hz := Subgroup.mem_center_iff.mp (hc (hmem f j)) (f₀ k)⁻¹
      simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
      calc
        (f₀ k)⁻¹ * (f₀ j)⁻¹ * (f.1 j * f.1 k) = (f₀ k)⁻¹ * ((f₀ j)⁻¹ * f.1 j) * f.1 k := by
          group
        _ = (f₀ j)⁻¹ * f.1 j * (f₀ k)⁻¹ * f.1 k := by rw [hz]
        _ = (f₀ j)⁻¹ * f.1 j * ((f₀ k)⁻¹ * f.1 k) := by group
  refine Nat.card_le_card_of_injective (fun f => ι.comp (difference f)) fun f f' h => ?_
  apply Subtype.ext
  ext j
  have hj : (f₀ j)⁻¹ * f.1 j = (f₀ j)⁻¹ * f'.1 j :=
    congrArg Subtype.val (hι (DFunLike.congr_fun h j))
  exact mul_left_cancel hj

/-- For a normal subgroup `N` of `R`, reducing modulo `π N` sends the surjections `J → R ⧸ N` to
surjections `J → P ⧸ π N` with fibres of at most `|Hom(J, C₂)|` elements. -/
private theorem card_surjective_quotient_le {R P J : Type*} [Group R] [Group P] [Group J]
    [Finite R] [Finite J] {π : R →* P} (hπ : Surjective π) (hc : π.ker ≤ Subgroup.center R)
    (h2 : Nat.card π.ker ≤ 2) (N : Subgroup R) [N.Normal] :
    Nat.card {f : J →* R ⧸ N // Surjective f} ≤
      Nat.card (J →* C₂) * Nat.card (OrbitQuotientMap J P) := by
  have : Finite P := Finite.of_surjective π hπ
  have hS : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπ
  let q : R ⧸ N →* P ⧸ N.map π := QuotientGroup.map N (N.map π) π (Subgroup.le_comap_map π N)
  have hq : Surjective q := by
    intro y
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨r, rfl⟩ := hπ p
    exact ⟨r, rfl⟩
  have hker : q.ker ≤ π.ker.map (QuotientGroup.mk' N) := by
    intro z hz
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective z
    rw [MonoidHom.mem_ker, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hz
    obtain ⟨n, hn, hnr⟩ := Subgroup.mem_map.mp hz
    refine ⟨n⁻¹ * r, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hnr, inv_mul_cancel]
    · rw [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        (QuotientGroup.eq_one_iff n).mpr hn, inv_one, one_mul]
  have hqc : q.ker ≤ Subgroup.center (R ⧸ N) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := hker hz
    rw [Subgroup.mem_center_iff]
    intro w
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective w
    rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Subgroup.mem_center_iff.mp (hc hk) r]
  have hq2 : Nat.card q.ker ≤ 2 :=
    (Subgroup.card_le_of_le hker).trans ((Nat.card_le_card_of_surjective _
      ((QuotientGroup.mk' N).subgroupMap_surjective π.ker)).trans h2)
  let reduce (f : {f : J →* R ⧸ N // Surjective f}) : {g : J →* P ⧸ N.map π // Surjective g} :=
    ⟨q.comp f.1, hq.comp f.2⟩
  have hfibre (g : {g : J →* P ⧸ N.map π // Surjective g}) :
      Nat.card {f // reduce f = g} ≤ Nat.card (J →* C₂) := by
    refine le_trans ?_ (card_lift_le q hqc hq2 g.1)
    refine Nat.card_le_card_of_injective
      (fun f => (⟨f.1.1, congrArg Subtype.val f.2⟩ : {f : J →* R ⧸ N // q.comp f = g.1}))
      fun f f' h => ?_
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  let embed (g : {g : J →* P ⧸ N.map π // Surjective g}) : OrbitQuotientMap J P :=
    ⟨⟨N.map π, hS⟩, g⟩
  have hembed : Injective embed := fun g g' h => eq_of_heq (Sigma.mk.inj h).2
  calc
    _ ≤ Nat.card (J →* C₂) * Nat.card {g : J →* P ⧸ N.map π // Surjective g} :=
      card_le_mul_card_of_fibre reduce _ hfibre
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective embed hembed)

/-- If the pair `(g, χ)` of a surjection `g` and a homomorphism `χ : J → C₂` is not surjective,
then `χ` is constant on the fibres of `g`. -/
private theorem eq_of_not_surjective_prod {J Q : Type*} [Group J] [Group Q] {g : J →* Q}
    (hg : Surjective g) {χ : J →* C₂} (h : ¬Surjective (g.prod χ)) {a b : J}
    (hab : g a = g b) : χ a = χ b := by
  by_contra hne
  apply h
  rintro ⟨y, c⟩
  obtain ⟨i, rfl⟩ := hg y
  have hk : χ (a⁻¹ * b) ≠ 1 := by
    rw [map_mul, map_inv, ne_eq, inv_mul_eq_one]
    exact hne
  have hgk : g (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
  by_cases hc : χ i = c
  · exact ⟨i, by rw [MonoidHom.prod_apply, hc]⟩
  · have hc' : ∀ u v w : C₂, u ≠ w → v ≠ 1 → u * v = w := by decide +kernel
    refine ⟨i * (a⁻¹ * b), Prod.ext ?_ ?_⟩
    · change g (i * (a⁻¹ * b)) = g i
      rw [map_mul, hgk, mul_one]
    · change χ (i * (a⁻¹ * b)) = c
      rw [map_mul]
      exact hc' _ _ _ hc hk

open Classical in
/-- A quotient map `(S, g)` onto `P` and a homomorphism `χ : J → C₂` give a quotient map onto
`P × C₂` and a function `P → C₂`: the surjection `(g, χ)` at `S × 1` when it is surjective, and
otherwise `g` at `S × C₂` together with the function through which `χ` factors. -/
private noncomputable def extend {J P : Type*} [Group J] [Group P] (x : OrbitQuotientMap J P)
    (χ : J →* C₂) : OrbitQuotientMap J (P × C₂) × (P → C₂) :=
  letI := x.1.2
  if h : Surjective (x.2.1.prod χ) then
    (ofSurjective ((QuotientGroup.mk' x.1.1).prodMap (MonoidHom.id C₂))
      (fun y => by
        obtain ⟨p, hp⟩ := QuotientGroup.mk'_surjective x.1.1 y.1
        exact ⟨(p, y.2), Prod.ext hp rfl⟩)
      (x.2.1.prod χ) h, 1)
  else
    (ofSurjective ((QuotientGroup.mk' x.1.1).comp (MonoidHom.fst P C₂))
      (fun y => by
        obtain ⟨p, hp⟩ := QuotientGroup.mk'_surjective x.1.1 y
        exact ⟨(p, 1), hp⟩)
      x.2.1 x.2.2,
      fun p => χ (surjInv x.2.2 (p : P ⧸ x.1.1)))

/-- `extend` is injective. -/
private theorem extend_injective {J P : Type*} [Group J] [Group P] :
    Injective (fun x : OrbitQuotientMap J P × (J →* C₂) => extend x.1 x.2) := by
  rintro ⟨⟨⟨S, hS⟩, ⟨g, hg⟩⟩, χ⟩ ⟨⟨⟨S', hS'⟩, ⟨g', hg'⟩⟩, χ'⟩ h
  have hgen : (Multiplicative.ofAdd 1 : C₂) ≠ 1 := by decide +kernel
  simp only [extend] at h
  split_ifs at h with h₁ h₂ h₂
  · have hN := ker_eq_of_ofSurjective_eq (hu := h₁) (hu' := h₂) (Prod.ext_iff.mp h).1
    have hSS : S = S' := by
      ext p
      have hp := SetLike.ext_iff.mp hN (p, 1)
      simpa [QuotientGroup.eq_one_iff] using hp
    subst hSS
    have hu := eq_of_ofSurjective_eq (hu := h₁) (hu' := h₂) (Prod.ext_iff.mp h).1
    have hgg : g = g' := MonoidHom.ext fun j => (Prod.ext_iff.mp (DFunLike.congr_fun hu j)).1
    have hχ : χ = χ' := MonoidHom.ext fun j => (Prod.ext_iff.mp (DFunLike.congr_fun hu j)).2
    subst hgg hχ
    rfl
  · have hN := ker_eq_of_ofSurjective_eq (hu := h₁) (hu' := hg') (Prod.ext_iff.mp h).1
    have hp := SetLike.ext_iff.mp hN (1, Multiplicative.ofAdd 1)
    simp [hgen] at hp
  · have hN := ker_eq_of_ofSurjective_eq (hu := hg) (hu' := h₂) (Prod.ext_iff.mp h).1
    have hp := SetLike.ext_iff.mp hN (1, Multiplicative.ofAdd 1)
    simp [hgen] at hp
  · have hN := ker_eq_of_ofSurjective_eq (hu := hg) (hu' := hg') (Prod.ext_iff.mp h).1
    have hSS : S = S' := by
      ext p
      have hp := SetLike.ext_iff.mp hN (p, 1)
      simpa [QuotientGroup.eq_one_iff] using hp
    subst hSS
    have hgg : g = g' := eq_of_ofSurjective_eq (hu := hg) (hu' := hg') (Prod.ext_iff.mp h).1
    subst hgg
    have hf := (Prod.ext_iff.mp h).2
    have hχ : χ = χ' := by
      ext j
      obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (g j)
      have hs : g (surjInv hg (p : P ⧸ S)) = g j := (surjInv_eq hg _).trans hp
      calc
        χ j = χ (surjInv hg (p : P ⧸ S)) := (eq_of_not_surjective_prod hg h₁ hs).symm
        _ = χ' (surjInv hg (p : P ⧸ S)) := congrFun hf p
        _ = χ' j := eq_of_not_surjective_prod hg h₂ hs
    subst hχ
    rfl

/-- At most `2 ^ |P|` pairs of a quotient map onto `P` and a homomorphism `J → C₂` give the same
quotient map onto `P × C₂`. -/
private theorem card_monoidHom_mul_card_le {J P : Type*} [Group J] [Group P] [Finite J]
    [Finite P] : Nat.card (J →* C₂) * Nat.card (OrbitQuotientMap J P) ≤
      2 ^ Nat.card P * Nat.card (OrbitQuotientMap J (P × C₂)) := by
  have h := Nat.card_le_card_of_injective _ (extend_injective (J := J) (P := P))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, card_multiplicative_zmod_two] at h
  calc
    _ = Nat.card (OrbitQuotientMap J P) * Nat.card (J →* C₂) := mul_comm _ _
    _ ≤ Nat.card (OrbitQuotientMap J (P × C₂)) * 2 ^ Nat.card P := h
    _ = _ := mul_comm _ _

/-- Let `π : R → P` be a surjective homomorphism of finite groups whose kernel is central and has
at most two elements. Then for every finite group `J`,
`|Z_J(R)| ≤ ν(R) (1 + 2 ^ |P|) |Z_J(P × C₂)|`, where `ν(R)` is the number of normal subgroups
of `R` and `C₂ = Multiplicative (ZMod 2)`. -/
theorem card_orbitQuotientMap_le_of_ker_le_center {R P : Type*} [Group R] [Group P] [Finite R]
    {π : R →* P} (hπ : Surjective π) (hc : π.ker ≤ Subgroup.center R) (h2 : Nat.card π.ker ≤ 2)
    (J : Type*) [Group J] [Finite J] :
    Nat.card (OrbitQuotientMap J R) ≤
      Nat.card {N : Subgroup R // N.Normal} * (1 + 2 ^ Nat.card P) *
        Nat.card (OrbitQuotientMap J (P × Multiplicative (ZMod 2))) := by
  have : Finite P := Finite.of_surjective π hπ
  let := Fintype.ofFinite {N : Subgroup R // N.Normal}
  have (N : {N : Subgroup R // N.Normal}) :
      Finite (letI := N.2; {f : J →* R ⧸ N.1 // Surjective f}) := by
    have := N.2
    infer_instance
  calc
    Nat.card (OrbitQuotientMap J R) =
        ∑ N : {N : Subgroup R // N.Normal},
          (letI := N.2; Nat.card {f : J →* R ⧸ N.1 // Surjective f}) :=
      Nat.card_sigma
    _ ≤ ∑ _N : {N : Subgroup R // N.Normal},
          Nat.card (J →* C₂) * Nat.card (OrbitQuotientMap J P) :=
      Finset.sum_le_sum fun N _ => letI := N.2; card_surjective_quotient_le hπ hc h2 N.1
    _ = Nat.card {N : Subgroup R // N.Normal} *
          (Nat.card (J →* C₂) * Nat.card (OrbitQuotientMap J P)) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.card_eq_fintype_card (α := {N : Subgroup R // N.Normal})]
    _ ≤ Nat.card {N : Subgroup R // N.Normal} *
          (2 ^ Nat.card P * Nat.card (OrbitQuotientMap J (P × C₂))) :=
      Nat.mul_le_mul_left _ card_monoidHom_mul_card_le
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact Nat.le_add_left _ _

end Erdos1162
