module

public import Erdos1162.LeadingCoordinates
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Degree layers and the rigidity of large heads.

Coordinates `C : V → k^{16}` and a labelling `φ` of the sixteen positions by sets of
variables define the degree-`d` layer `Λ_d(C, φ)`, the vectors whose coordinates
vanish at the positions labelled by fewer than `d` variables. When labels shrink
along the order of positions, a subspace lies in `Λ_d` iff the labels of its
leading coordinates have at least `d` variables, and, for injective `C`, it contains
`Λ_d` once its leading set contains every position labelled by at least `d`
variables.

Let `K ≤ B` satisfy the raising condition: a position of `L_C(B)` forces every
position with a strictly larger label into `L_C(K)`. The labels of the
`dim B - dim K` positions of `L_C(B) \ L_C(K)` then form an antichain of subsets of
`Fin 4`. A head of dimension five forces `B ⊆ Λ_2`, since an antichain none of
whose members strictly contains a label of at most one variable has at most four
members, by Sperner's theorem on the other three variables. A head of dimension six
gives `B = Λ_2` and `Λ_3 ⊆ K`, since by the LYM inequality an antichain of six
subsets of `Fin 4` consists of the six two-element subsets. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

variable {k V : Type*}

section Layer

variable [Semiring k] [AddCommMonoid V] [Module k V]

/-- The degree-`d` layer `Λ_d(C, φ)`: the vectors `x` with `C(x)_b = 0` at every position `b`
whose label `φ(b)` has fewer than `d` variables. It is the kernel of `C` followed by the
restriction of coordinate vectors to those positions. -/
def degreeLayer (C : V →ₗ[k] Fin 16 → k) (φ : Fin 16 → Finset (Fin 4)) (d : ℕ) :
    Submodule k V :=
  LinearMap.ker
    (LinearMap.funLeft k k (Subtype.val : {b : Fin 16 // (φ b).card < d} → Fin 16) ∘ₗ C)

variable {C : V →ₗ[k] Fin 16 → k} {φ : Fin 16 → Finset (Fin 4)} {d : ℕ}

/-- A vector lies in `Λ_d(C, φ)` iff `C(x)_b = 0` at every position `b` with `|φ(b)| < d`. -/
@[simp]
theorem mem_degreeLayer {x : V} :
    x ∈ degreeLayer C φ d ↔ ∀ b, (φ b).card < d → C x b = 0 := by
  rw [degreeLayer, LinearMap.mem_ker, LinearMap.comp_apply, funext_iff, Subtype.forall]
  rfl

/-- The leading coordinate of a vector of `Λ_d` carries a label of at least `d` variables. -/
theorem le_card_of_mem_degreeLayer {x : V} {a : Fin 16} (hx : x ∈ degreeLayer C φ d)
    (ha : IsLeadingCoordinate C x a) : d ≤ (φ a).card :=
  not_lt.mp fun h => ha.apply_ne_zero (mem_degreeLayer.mp hx a h)

/-- When labels shrink along the order, a vector whose leading coordinate carries a label
of at least `d` variables lies in `Λ_d`. -/
theorem mem_degreeLayer_of_isLeadingCoordinate (hφ : Antitone fun a => (φ a).card) {x : V}
    {a : Fin 16} (hx : IsLeadingCoordinate C x a) (ha : d ≤ (φ a).card) :
    x ∈ degreeLayer C φ d := by
  rw [mem_degreeLayer]
  intro b hb
  by_contra hne
  have hba : (φ a).card ≤ (φ b).card :=
    hφ ((isLeadingCoordinate_iff_isLeadingPosition.mp hx).le_of_apply_ne_zero hne)
  omega

/-- When labels shrink along the order, a subspace whose leading coordinates all carry
labels of at least `d` variables lies in `Λ_d`. -/
theorem le_degreeLayer_of_forall_le_card (hφ : Antitone fun a => (φ a).card)
    {S : Submodule k V} (hS : ∀ a ∈ leadingSet C S, d ≤ (φ a).card) :
    S ≤ degreeLayer C φ d := by
  intro x hx
  by_cases hCx : C x = 0
  · rw [mem_degreeLayer]
    intro b _
    rw [hCx, Pi.zero_apply]
  · obtain ⟨a, ha⟩ := exists_isLeadingPosition hCx
    exact mem_degreeLayer_of_isLeadingCoordinate hφ ha (hS a (mem_leadingSet.mpr ⟨x, hx, ha⟩))

end Layer

section Antichain

/-- Sperner's theorem on three variables: an antichain of sets of variables avoiding `i` has
at most three members. -/
private theorem card_le_three_of_isAntichain {𝒜 : Finset (Finset (Fin 4))} {i : Fin 4}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 4)))) (hi : ∀ T ∈ 𝒜, i ∉ T) :
    𝒜.card ≤ 3 := by
  have hmap (T : Finset (Fin 4)) (hT : T ∈ 𝒜) :
      (T.subtype (· ≠ i)).map (Function.Embedding.subtype (· ≠ i)) = T :=
    Finset.subtype_map_of_mem fun j hj hji => hi T hT (hji ▸ hj)
  have hinj : Set.InjOn (Finset.subtype (· ≠ i)) (𝒜 : Set (Finset (Fin 4))) := by
    intro T hT U hU h
    rw [← hmap T hT, ← hmap U hU, h]
  have hanti : IsAntichain (· ⊆ ·)
      ((𝒜.image (Finset.subtype (· ≠ i)) : Finset _) : Set (Finset {j : Fin 4 // j ≠ i})) := by
    intro X hX Y hY hXY hsub
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hY
    have hTU : T ⊆ U := by
      rw [← hmap T hT, ← hmap U hU]
      exact Finset.map_subset_map.mpr hsub
    exact h𝒜 hT hU (fun h => hXY (h ▸ rfl)) hTU
  have hcard := hanti.sperner
  rw [Finset.card_image_of_injOn hinj, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_subtype_eq] at hcard
  exact hcard

/-- An antichain of sets of variables, none of which strictly contains a given set `T` of at
most one variable, has at most four members. -/
private theorem card_le_four_of_isAntichain {𝒜 : Finset (Finset (Fin 4))} {T : Finset (Fin 4)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 4)))) (hT : T.card ≤ 1)
    (hT𝒜 : ∀ U ∈ 𝒜, ¬T ⊂ U) : 𝒜.card ≤ 4 := by
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hT
  -- Every member contains `i` only if it is `{i}`.
  have hsub : 𝒜 ⊆ insert {i} (𝒜.filter fun U => i ∉ U) := by
    intro U hU
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hiU : i ∈ U
    · refine Or.inl (by_contra fun hne => hT𝒜 U hU (hi.trans_ssubset ?_))
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hiU, Ne.symm hne⟩
    · exact Or.inr ⟨hU, hiU⟩
  have hthree : (𝒜.filter fun U => i ∉ U).card ≤ 3 :=
    card_le_three_of_isAntichain (h𝒜.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      fun U hU => (Finset.mem_filter.mp hU).2
  calc 𝒜.card ≤ (insert {i} (𝒜.filter fun U => i ∉ U)).card := Finset.card_le_card hsub
    _ ≤ (𝒜.filter fun U => i ∉ U).card + 1 := Finset.card_insert_le _ _
    _ ≤ 4 := by omega

/-- By the LYM inequality, an antichain of at least six subsets of `Fin 4` consists of the six
two-element subsets. -/
private theorem eq_powersetCard_two_of_isAntichain {𝒜 : Finset (Finset (Fin 4))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 4)))) (hcard : 6 ≤ 𝒜.card) :
    𝒜 = Finset.powersetCard 2 Finset.univ := by
  have hchoose : ∀ T : Finset (Fin 4), 0 < (4 : ℕ).choose T.card ∧
      (4 : ℕ).choose T.card ≤ 6 ∧ (T.card ≠ 2 → (4 : ℕ).choose T.card < 6) := by
    decide +kernel
  have hlym := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) h𝒜
  rw [Fintype.card_fin] at hlym
  have hsize : ∀ T ∈ 𝒜, T.card = 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT, hT2⟩ := hcon
    have hlt : ∑ _U ∈ 𝒜, (6 : ℚ)⁻¹ < ∑ U ∈ 𝒜, ((4 : ℕ).choose U.card : ℚ)⁻¹ := by
      refine Finset.sum_lt_sum (fun U _ => ?_) ⟨T, hT, ?_⟩
      · obtain ⟨h₀, h₆, -⟩ := hchoose U
        exact (inv_le_inv₀ (by norm_num) (by exact_mod_cast h₀)).mpr (by exact_mod_cast h₆)
      · obtain ⟨h₀, -, h₆⟩ := hchoose T
        exact (inv_lt_inv₀ (by norm_num) (by exact_mod_cast h₀)).mpr (by exact_mod_cast h₆ hT2)
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have h₆ : (6 : ℚ) ≤ 𝒜.card := by exact_mod_cast hcard
    nlinarith
  refine Finset.eq_of_subset_of_card_le
    (fun T hT => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hsize T hT⟩) ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact hcard

end Antichain

section Rigidity

variable [Field k] [AddCommGroup V] [Module k V] {C : V →ₗ[k] Fin 16 → k}
  {φ : Fin 16 → Finset (Fin 4)} {d : ℕ}

/-- Under injective coordinates, a subspace whose leading set contains every position with a
label of at least `d` variables contains `Λ_d`, when labels shrink along the order. -/
theorem degreeLayer_le_of_forall_mem_leadingSet (hC : Function.Injective C)
    (hφ : Antitone fun a => (φ a).card) {S : Submodule k V}
    (hS : ∀ a, d ≤ (φ a).card → a ∈ leadingSet C S) : degreeLayer C φ d ≤ S := by
  have : FiniteDimensional k V := FiniteDimensional.of_injective C hC
  -- Every leading coordinate of `Λ_d` is attained in `S ⊓ Λ_d`.
  have hsub : leadingSet C (degreeLayer C φ d) ⊆ leadingSet C (S ⊓ degreeLayer C φ d) := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := mem_leadingSet.mp ha
    have hda := le_card_of_mem_degreeLayer hx hxa
    obtain ⟨y, hy, hya⟩ := mem_leadingSet.mp (hS a hda)
    exact mem_leadingSet.mpr
      ⟨y, Submodule.mem_inf.mpr ⟨hy, mem_degreeLayer_of_isLeadingCoordinate hφ hya hda⟩, hya⟩
  have hle : Module.finrank k (degreeLayer C φ d) ≤
      Module.finrank k ↥(S ⊓ degreeLayer C φ d) := by
    rw [← card_leadingSet hC, ← card_leadingSet hC]
    exact Finset.card_le_card hsub
  rw [← Submodule.eq_of_le_of_finrank_le inf_le_right hle]
  exact inf_le_left

variable {K B : Submodule k V}

/-- Under injective coordinates, `|L_C(B) \ L_C(K)| + dim K = dim B` for `K ≤ B`. -/
private theorem card_sdiff_leadingSet_add_finrank (hC : Function.Injective C) (hKB : K ≤ B) :
    (leadingSet C B \ leadingSet C K).card + Module.finrank k K = Module.finrank k B := by
  have hle := Finset.card_le_card (leadingSet_mono (C := C) hKB)
  rw [Finset.card_sdiff_of_subset (leadingSet_mono hKB)]
  rw [card_leadingSet hC, card_leadingSet hC] at hle ⊢
  omega

/-- Under the raising condition, no position of `L_C(B) \ L_C(K)` carries a label strictly
containing the label of a position of `L_C(B)`. -/
private theorem not_ssubset_of_mem_sdiff
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K) {a c : Fin 16}
    (ha : a ∈ leadingSet C B) (hc : c ∈ leadingSet C B \ leadingSet C K) : ¬φ a ⊂ φ c :=
  fun h => (Finset.mem_sdiff.mp hc).2 (hraise a c h ha)

/-- Under the raising condition, the labels of `L_C(B) \ L_C(K)` form an antichain. -/
private theorem isAntichain_image_sdiff_leadingSet
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K) :
    IsAntichain (· ⊆ ·)
      (((leadingSet C B \ leadingSet C K).image φ : Finset _) : Set (Finset (Fin 4))) := by
  intro X hX Y hY hXY hsub
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hY
  exact not_ssubset_of_mem_sdiff hraise (Finset.mem_sdiff.mp ha).1 hc
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hXY⟩)

/-- A head of five: under injective coordinates `C`, an injective labelling `φ` whose labels
shrink along the order, and the raising condition for `K ≤ B`, if `dim B ≥ dim K + 5`, then
`B ⊆ Λ_2(C, φ)`. -/
theorem le_degreeLayer_two_of_finrank_add_five_le (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hφ : Antitone fun a => (φ a).card) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k K + 5 ≤ Module.finrank k B) : B ≤ degreeLayer C φ 2 := by
  refine le_degreeLayer_of_forall_le_card hφ fun a ha => ?_
  by_contra hlt
  have hfour := card_le_four_of_isAntichain (isAntichain_image_sdiff_leadingSet hraise)
    (T := φ a) (by omega) fun U hU => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hU
      exact not_ssubset_of_mem_sdiff hraise ha hc
  rw [Finset.card_image_of_injective _ hφinj] at hfour
  have := card_sdiff_leadingSet_add_finrank hC hKB
  omega

/-- For a head of six, the labels of `L_C(B) \ L_C(K)` are the six two-element sets. -/
private theorem image_sdiff_leadingSet_eq_powersetCard (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k B = Module.finrank k K + 6) :
    (leadingSet C B \ leadingSet C K).image φ = Finset.powersetCard 2 Finset.univ := by
  refine eq_powersetCard_two_of_isAntichain (isAntichain_image_sdiff_leadingSet hraise) ?_
  rw [Finset.card_image_of_injective _ hφinj]
  have := card_sdiff_leadingSet_add_finrank hC hKB
  omega

/-- For a head of six, every position with a label of at least three variables lies in
`L_C(K)`. -/
private theorem mem_leadingSet_of_three_le_card (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k B = Module.finrank k K + 6) {b : Fin 16} (hb : 3 ≤ (φ b).card) :
    b ∈ leadingSet C K := by
  obtain ⟨T, hT, hT2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (φ b).card by omega)
  have hmem : T ∈ (leadingSet C B \ leadingSet C K).image φ := by
    rw [image_sdiff_leadingSet_eq_powersetCard hC hφinj hKB hraise hdim]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT2⟩
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hmem
  refine hraise c b (Finset.ssubset_iff_subset_ne.mpr ⟨hT, fun h => ?_⟩) (Finset.mem_sdiff.mp hc).1
  rw [h] at hT2
  omega

/-- For a head of six, every position with a label of at least two variables lies in
`L_C(B)`. -/
private theorem mem_leadingSet_of_two_le_card (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k B = Module.finrank k K + 6) {b : Fin 16} (hb : 2 ≤ (φ b).card) :
    b ∈ leadingSet C B := by
  rcases hb.eq_or_lt with hb | hb
  · have hmem : φ b ∈ (leadingSet C B \ leadingSet C K).image φ := by
      rw [image_sdiff_leadingSet_eq_powersetCard hC hφinj hKB hraise hdim]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb.symm⟩
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp hmem
    rw [← hφinj hcb]
    exact (Finset.mem_sdiff.mp hc).1
  · exact leadingSet_mono hKB (mem_leadingSet_of_three_le_card hC hφinj hKB hraise hdim hb)

/-- A head of six: under injective coordinates `C`, an injective labelling `φ` whose labels
shrink along the order, and the raising condition for `K ≤ B`, if `dim B = dim K + 6`, then
`B = Λ_2(C, φ)` and `Λ_3(C, φ) ⊆ K`. -/
theorem eq_degreeLayer_two_and_degreeLayer_three_le_of_finrank_eq_add_six
    (hC : Function.Injective C) (hφinj : Function.Injective φ) (hφ : Antitone fun a => (φ a).card)
    (hKB : K ≤ B) (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k B = Module.finrank k K + 6) :
    B = degreeLayer C φ 2 ∧ degreeLayer C φ 3 ≤ K :=
  ⟨le_antisymm (le_degreeLayer_two_of_finrank_add_five_le hC hφinj hφ hKB hraise (by omega))
      (degreeLayer_le_of_forall_mem_leadingSet hC hφ fun _ hb =>
        mem_leadingSet_of_two_le_card hC hφinj hKB hraise hdim hb),
    degreeLayer_le_of_forall_mem_leadingSet hC hφ fun _ hb =>
      mem_leadingSet_of_three_le_card hC hφinj hKB hraise hdim hb⟩

end Rigidity

section Card

variable [AddCommGroup V] [Module (ZMod 2) V] {C : V →ₗ[ZMod 2] Fin 16 → ZMod 2}
  {φ : Fin 16 → Finset (Fin 4)} {K B : Submodule (ZMod 2) V}

/-- Under injective coordinates, a subspace over `𝔽₂` has `2 ^ dim` elements. -/
private theorem natCard_eq_two_pow_finrank (hC : Function.Injective C) (S : Submodule (ZMod 2) V) :
    Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
  have : FiniteDimensional (ZMod 2) V := FiniteDimensional.of_injective C hC
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- A head of five, in cardinalities: under the assumptions of
`le_degreeLayer_two_of_finrank_add_five_le` over `𝔽₂`, if `|B| ≥ 32 |K|`, then
`B ⊆ Λ_2(C, φ)`. -/
theorem le_degreeLayer_two_of_mul_card_le (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hφ : Antitone fun a => (φ a).card) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hcard : 32 * Nat.card K ≤ Nat.card B) : B ≤ degreeLayer C φ 2 := by
  refine le_degreeLayer_two_of_finrank_add_five_le hC hφinj hφ hKB hraise ?_
  rw [natCard_eq_two_pow_finrank hC, natCard_eq_two_pow_finrank hC] at hcard
  have hpow : 2 ^ (Module.finrank (ZMod 2) K + 5) ≤ 2 ^ Module.finrank (ZMod 2) B := by
    rw [pow_add]
    linarith
  exact (Nat.pow_le_pow_iff_right (by decide)).mp hpow

/-- A head of six, in cardinalities: under the assumptions of
`eq_degreeLayer_two_and_degreeLayer_three_le_of_finrank_eq_add_six` over `𝔽₂`, if
`|B| = 64 |K|`, then `B = Λ_2(C, φ)` and `Λ_3(C, φ) ⊆ K`. -/
theorem eq_degreeLayer_two_and_degreeLayer_three_le_of_card_eq_mul (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hφ : Antitone fun a => (φ a).card) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hcard : Nat.card B = 64 * Nat.card K) :
    B = degreeLayer C φ 2 ∧ degreeLayer C φ 3 ≤ K := by
  refine eq_degreeLayer_two_and_degreeLayer_three_le_of_finrank_eq_add_six hC hφinj hφ hKB
    hraise ?_
  rw [natCard_eq_two_pow_finrank hC, natCard_eq_two_pow_finrank hC] at hcard
  have hpow : 2 ^ Module.finrank (ZMod 2) B = 2 ^ (Module.finrank (ZMod 2) K + 6) := by
    rw [pow_add, hcard]
    ring
  exact Nat.pow_right_injective le_rfl hpow

end Card

end Erdos1162.AlgebraicNormalForm
