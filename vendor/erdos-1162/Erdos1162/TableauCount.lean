module

public import Erdos1162.NormalGenerationNumber
public import Erdos1162.SupportFiltration
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Atoms.Finite

/-! The number of nilpotent subdirect subgroups with a prescribed tableau.

For finite groups `A k` with `k < t`, the family `𝓕(L)` consists of the nilpotent subdirect
subgroups of `∏ k, A k` with prescribed leading images `L k`, and `𝓕(L, R)` of those members
that also have prescribed tableau entries `R k j`. Lifts to `S_{<k+1}` of normal generators of
the leading images `L k` generate a member `S`. Each lift of a generator of `L k` is determined
up to `S_{<k}`, whose order is the product of the orders of the `L j` with `j < k`, and its
coordinates lie in the entries `R k j`. Counting the pairs of a member and a system of lifts
bounds the size of `𝓕(L, R)`; the density form of the bound takes binary logarithms. -/

@[expose] public section

namespace Erdos1162

open Subgroup

/-- In a finite nilpotent group, the normal closure of a proper subgroup is proper: the
subgroup lies in a maximal subgroup, which is normal. -/
theorem normalClosure_ne_top_of_ne_top {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {H : Subgroup G} (hH : H ≠ ⊤) : normalClosure (H : Set G) ≠ ⊤ := by
  obtain ⟨M, hM, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hH
  have := NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  exact ne_top_of_le_ne_top hM.1 (normalClosure_le_normal hHM)

variable {t : ℕ} {A : Fin t → Type*} [∀ k, Group (A k)]

/-- Let `S` be a finite nilpotent subdirect subgroup of `∏ k, A k`, and let `X` be a set of
elements of `S` such that for every `k` the coordinates at `k` of the elements of `X` in
`S_{<k+1}` normally generate a subgroup of `A k` containing the leading image `L_k(S)`. Then `X`
generates `S`. -/
theorem closure_eq_top_of_leadingImage_le {S : Subgroup (∀ k, A k)} [Finite S]
    [Group.IsNilpotent S] (hS : IsSubdirect S) {X : Set S}
    (hX : ∀ k : Fin t, leadingImage S k ≤
      normalClosure (coordinateProjection S k '' (X ∩ supportFiltration S (k + 1)))) :
    closure X = ⊤ := by
  by_contra h
  apply normalClosure_ne_top_of_ne_top h
  rw [eq_top_iff, ← normalClosure_eq_top_of_leadingImage_le hS hX]
  exact normalClosure_mono subset_closure

/-- The family `𝓕(L)` of the nilpotent subdirect subgroups `S` of `∏ k, A k` with leading images
`L_k(S) = L k` for every `k`. -/
def leadingImageFamily (L : ∀ k, Subgroup (A k)) : Set (Subgroup (∀ k, A k)) :=
  {S | IsSubdirect S ∧ Group.IsNilpotent S ∧ ∀ k, leadingImage S k = L k}

/-- The family `𝓕(L, R)` of the members `S` of `𝓕(L)` with tableau entries `T_{k,j}(S) = R k j`
for all `k` and `j`. -/
def tableauFamily (L : ∀ k, Subgroup (A k)) (R : Fin t → (j : Fin t) → Subgroup (A j)) :
    Set (Subgroup (∀ k, A k)) :=
  {S | S ∈ leadingImageFamily L ∧ ∀ k j, tableauEntry S k j = R k j}

/-- A subgroup `S` lies in `𝓕(L, R)` exactly when it is subdirect and nilpotent, its leading
images are the `L k` and its tableau entries are the `R k j`. -/
theorem mem_tableauFamily {L : ∀ k, Subgroup (A k)} {R : Fin t → (j : Fin t) → Subgroup (A j)}
    {S : Subgroup (∀ k, A k)} :
    S ∈ tableauFamily L R ↔ IsSubdirect S ∧ Group.IsNilpotent S ∧
      (∀ k, leadingImage S k = L k) ∧ ∀ k j, tableauEntry S k j = R k j := by
  simp only [tableauFamily, leadingImageFamily, Set.mem_ofPred_eq, and_assoc]

/-- The count of `𝓕(L, R)` for normal generators `G k` of the `L k` given as tuples of lengths
`d k`. -/
private theorem card_tableauFamily_mul_prod_le_of_normalClosure [∀ k, Finite (A k)]
    (L : ∀ k, Subgroup (A k)) (R : Fin t → (j : Fin t) → Subgroup (A j)) {d : Fin t → ℕ}
    (G : ∀ k, Fin (d k) → A k) (hG : ∀ k, normalClosure (Set.range (G k)) = L k) :
    Nat.card (tableauFamily L R) *
        ∏ k, (∏ j ∈ Finset.univ.filter (· < k), Nat.card (L j)) ^ d k ≤
      ∏ k, (∏ j, Nat.card (R k j)) ^ d k := by
  classical
  -- For every member `S`, fix a lift `x S k g ∈ S_{<k+1}` of each generator `G k g`.
  have hlift : ∀ (S : tableauFamily L R) (k : Fin t) (g : Fin (d k)),
      ∃ x ∈ supportFiltration S.1 (k + 1), coordinateProjection S.1 k x = G k g := by
    intro S k g
    have hg : G k g ∈ leadingImage S.1 k := by
      rw [(mem_tableauFamily.mp S.2).2.2.1 k, ← hG k]
      exact subset_normalClosure (Set.mem_range_self g)
    exact mem_map.mp hg
  choose x hx hxG using hlift
  -- The other lifts are `x S k g * u k g` with `u k g ∈ S_{<k}`.
  have hmem : ∀ (S : tableauFamily L R) (u : ∀ k, Fin (d k) → supportFiltration S.1 k) (k : Fin t)
      (g : Fin (d k)), x S k g * u k g ∈ supportFiltration S.1 (k + 1) := fun S u k g =>
    mul_mem (hx S k g) (supportFiltration_le_succ S.1 k (u k g).2)
  -- A system of lifts generates the member.
  have hgen : ∀ (S : tableauFamily L R) (u : ∀ k, Fin (d k) → supportFiltration S.1 k),
      S.1 = closure (Set.range fun p : Σ k, Fin (d k) =>
        ((x S p.1 p.2 * u p.1 p.2 : S.1) : ∀ k, A k)) := by
    intro S u
    obtain ⟨hsub, hnil, hL, -⟩ := mem_tableauFamily.mp S.2
    have htop : closure (Set.range fun p : Σ k, Fin (d k) => x S p.1 p.2 * u p.1 p.2) = ⊤ := by
      refine closure_eq_top_of_leadingImage_le hsub fun k => ?_
      rw [hL k, ← hG k]
      refine normalClosure_mono ?_
      rintro _ ⟨g, rfl⟩
      refine ⟨x S k g * u k g, ⟨⟨⟨k, g⟩, rfl⟩, hmem S u k g⟩, ?_⟩
      rw [map_mul, hxG, coordinateProjection_apply, mem_supportFiltration.mp (u k g).2 k le_rfl,
        mul_one]
    rw [show (fun p : Σ k, Fin (d k) => ((x S p.1 p.2 * u p.1 p.2 : S.1) : ∀ k, A k)) =
        S.1.subtype ∘ fun p => x S p.1 p.2 * u p.1 p.2 from rfl, Set.range_comp,
      ← MonoidHom.map_closure, htop, ← MonoidHom.range_eq_map, range_subtype]
  -- Recording the coordinates of all lifts is injective on pairs of a member and a system of
  -- lifts, and the coordinates of a lift of a generator of `L k` lie in the entries `R k j`.
  have hR : ∀ (S : tableauFamily L R) (u : ∀ k, Fin (d k) → supportFiltration S.1 k) k g j,
      ((x S k g * u k g : S.1) : ∀ k, A k) j ∈ R k j := by
    intro S u k g j
    rw [← (mem_tableauFamily.mp S.2).2.2.2 k j]
    exact mem_map_of_mem (coordinateProjection S.1 j) (hmem S u k g)
  have hinj : Function.Injective fun p : (S : tableauFamily L R) ×
      (∀ k, Fin (d k) → supportFiltration S.1 k) =>
      fun k g j => (⟨((x p.1 k g * p.2 k g : p.1.1) : ∀ k, A k) j, hR p.1 p.2 k g j⟩ : R k j) := by
    rintro ⟨S, u⟩ ⟨S', u'⟩ h
    have hl : ∀ k g, ((x S k g * u k g : S.1) : ∀ k, A k) =
        ((x S' k g * u' k g : S'.1) : ∀ k, A k) :=
      fun k g => funext fun j => congrArg Subtype.val (congrFun (congrFun (congrFun h k) g) j)
    -- The lifts determine the member, and then the elements `u k g`.
    obtain rfl : S = S' := Subtype.ext <| (hgen S u).trans <| Eq.trans
      (congrArg (fun f : (Σ k, Fin (d k)) → ∀ k, A k => closure (Set.range f))
        (funext fun p => hl p.1 p.2))
      (hgen S' u').symm
    obtain rfl : u = u' :=
      funext fun k => funext fun g => Subtype.ext (mul_left_cancel (Subtype.ext (hl k g)))
    rfl
  -- Count both sides.
  have := Fintype.ofFinite (tableauFamily L R)
  have hcard : ∀ S : tableauFamily L R, Nat.card (∀ k, Fin (d k) → supportFiltration S.1 k) =
      ∏ k, (∏ j ∈ Finset.univ.filter (· < k), Nat.card (L j)) ^ d k := by
    intro S
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Nat.card_fun, Nat.card_fin, card_supportFiltration]
    congr 1
    refine Finset.prod_congr (Finset.filter_congr fun j _ => Fin.lt_def.symm) fun j _ => ?_
    rw [(mem_tableauFamily.mp S.2).2.2.1 j]
  calc Nat.card (tableauFamily L R) *
        ∏ k, (∏ j ∈ Finset.univ.filter (· < k), Nat.card (L j)) ^ d k
      = Nat.card ((S : tableauFamily L R) × (∀ k, Fin (d k) → supportFiltration S.1 k)) := by
        rw [Nat.card_sigma, Finset.sum_congr rfl fun S _ => hcard S, Finset.sum_const,
          Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := tableauFamily L R)]
    _ ≤ Nat.card (∀ k, Fin (d k) → ∀ j, R k j) := Nat.card_le_card_of_injective _ hinj
    _ = ∏ k, (∏ j, Nat.card (R k j)) ^ d k := by
        rw [Nat.card_pi]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Nat.card_fun, Nat.card_fin, Nat.card_pi]

/-- Let every `A k` be finite, and put `d k = d_{A k}(L k)`. Then
`|𝓕(L, R)| · ∏_k (∏_{j<k} |L j|)^{d k} ≤ ∏_k (∏_j |R k j|)^{d k}`. -/
theorem card_tableauFamily_mul_prod_le [∀ k, Finite (A k)] (L : ∀ k, Subgroup (A k))
    (R : Fin t → (j : Fin t) → Subgroup (A j)) :
    Nat.card (tableauFamily L R) *
        ∏ k, (∏ j ∈ Finset.univ.filter (· < k), Nat.card (L j)) ^ normalGenerationNumber (L k) ≤
      ∏ k, (∏ j, Nat.card (R k j)) ^ normalGenerationNumber (L k) := by
  rcases isEmpty_or_nonempty (tableauFamily L R) with hF | ⟨⟨S₀, hS₀⟩⟩
  · simp
  obtain ⟨hsub, -, hL, -⟩ := mem_tableauFamily.mp hS₀
  -- A member shows that the `L k` are normal; fix normal generators of each.
  have hG : ∀ k, ∃ g : Fin (normalGenerationNumber (L k)) → A k,
      normalClosure (Set.range g) = L k := fun k => by
    have : (L k).Normal := by
      rw [← hL k]
      exact hsub.normal_leadingImage k
    exact exists_normalClosure_range_eq_of_normalGenerationNumber_le le_rfl
  choose G hG using hG
  exact card_tableauFamily_mul_prod_le_of_normalClosure L R G hG

/-- The binary logarithm of `∏ i, (∏ j ∈ s i, a i j) ^ n i` for positive `a i j`. -/
private theorem logb_prod_pow_prod {ι κ : Type*} [Fintype ι] (s : ι → Finset κ) (n : ι → ℕ)
    (a : ι → κ → ℝ) (ha : ∀ i j, 0 < a i j) :
    Real.logb 2 (∏ i, (∏ j ∈ s i, a i j) ^ n i) = ∑ i, n i * ∑ j ∈ s i, Real.logb 2 (a i j) := by
  rw [Real.logb_prod _ _ fun i _ => (pow_pos (Finset.prod_pos fun j _ => ha i j) _).ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.logb_pow, Real.logb_prod _ _ fun j _ => (ha i j).ne']

/-- Let every `A k` be finite, put `d k = d_{A k}(L k)`, and let `γ ν : Fin t → ℝ` satisfy
`log₂ |R k j| ≤ γ k * ν j` for `j ≤ k` and `log₂ |L j| = γ j * ν j` for every `j`. Then
`|𝓕(L, R)| ≤ 2 ^ ∑_k (γ k * ν k + ∑_{j<k} (γ k - γ j) * ν j) * d k`. -/
theorem card_tableauFamily_le_two_rpow [∀ k, Finite (A k)] (L : ∀ k, Subgroup (A k))
    (R : Fin t → (j : Fin t) → Subgroup (A j)) (γ ν : Fin t → ℝ)
    (hR : ∀ k j, j ≤ k → Real.logb 2 (Nat.card (R k j)) ≤ γ k * ν j)
    (hL : ∀ j, Real.logb 2 (Nat.card (L j)) = γ j * ν j) :
    (Nat.card (tableauFamily L R) : ℝ) ≤
      2 ^ (∑ k, (γ k * ν k + ∑ j ∈ Finset.univ.filter (· < k), (γ k - γ j) * ν j) *
        normalGenerationNumber (L k)) := by
  rcases isEmpty_or_nonempty (tableauFamily L R) with hF | hF
  · rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact Real.rpow_nonneg zero_le_two _
  obtain ⟨S₀, hS₀⟩ := hF.some
  -- A member shows that the entries above the diagonal are trivial.
  have hone : ∀ k j, k < j → Nat.card (R k j) = 1 := fun k j hkj => by
    rw [← (mem_tableauFamily.mp hS₀).2.2.2 k j]
    exact card_tableauEntry_eq_one_of_lt S₀ hkj
  have hFpos : (0 : ℝ) < Nat.card (tableauFamily L R) := Nat.cast_pos.mpr Nat.card_pos
  have hLpos : ∀ j, (0 : ℝ) < Nat.card (L j) := fun j => Nat.cast_pos.mpr Nat.card_pos
  have hRpos : ∀ k j, (0 : ℝ) < Nat.card (R k j) := fun k j => Nat.cast_pos.mpr Nat.card_pos
  have hBpos : (0 : ℝ) < ∏ k, (∏ j ∈ Finset.univ.filter (· < k), (Nat.card (L j) : ℝ)) ^
      normalGenerationNumber (L k) :=
    Finset.prod_pos fun k _ => pow_pos (Finset.prod_pos fun j _ => hLpos j) _
  -- Take binary logarithms in the count.
  have hcount : (Nat.card (tableauFamily L R) : ℝ) *
      ∏ k, (∏ j ∈ Finset.univ.filter (· < k), (Nat.card (L j) : ℝ)) ^
        normalGenerationNumber (L k) ≤
      ∏ k, (∏ j, (Nat.card (R k j) : ℝ)) ^ normalGenerationNumber (L k) := by
    exact_mod_cast card_tableauFamily_mul_prod_le L R
  have hlog := Real.logb_le_logb_of_le one_lt_two (mul_pos hFpos hBpos) hcount
  rw [Real.logb_mul hFpos.ne' hBpos.ne', logb_prod_pow_prod _ _ _ fun _ j => hLpos j,
    logb_prod_pow_prod _ _ _ hRpos] at hlog
  simp only [hL] at hlog
  -- Bound each row of the tableau by the hypotheses.
  have hrow : ∀ k, ∑ j, Real.logb 2 (Nat.card (R k j)) ≤
      γ k * ν k + ∑ j ∈ Finset.univ.filter (· < k), γ k * ν j := by
    intro k
    calc ∑ j, Real.logb 2 (Nat.card (R k j))
        ≤ ∑ j, ((if j = k then γ k * ν k else 0) + (if j < k then γ k * ν j else 0)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rcases lt_trichotomy j k with h | rfl | h
          · rw [ite_eq_right h.ne, ite_eq_left h, zero_add]
            exact hR k j h.le
          · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero]
            exact hR j j le_rfl
          · rw [ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le), add_zero, hone k j h,
              Nat.cast_one, Real.logb_one]
      _ = γ k * ν k + ∑ j ∈ Finset.univ.filter (· < k), γ k * ν j := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_filter,
            ite_eq_left (Finset.mem_univ _)]
  have hrows : ∑ k, (normalGenerationNumber (L k) : ℝ) * ∑ j, Real.logb 2 (Nat.card (R k j)) ≤
      ∑ k, (normalGenerationNumber (L k) : ℝ) *
        (γ k * ν k + ∑ j ∈ Finset.univ.filter (· < k), γ k * ν j) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (Nat.cast_nonneg _)
  have heq : ∑ k, (γ k * ν k + ∑ j ∈ Finset.univ.filter (· < k), (γ k - γ j) * ν j) *
      (normalGenerationNumber (L k) : ℝ) =
      ∑ k, (normalGenerationNumber (L k) : ℝ) *
        (γ k * ν k + ∑ j ∈ Finset.univ.filter (· < k), γ k * ν j) -
      ∑ k, (normalGenerationNumber (L k) : ℝ) *
        ∑ j ∈ Finset.univ.filter (· < k), γ j * ν j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [← Real.logb_le_iff_le_rpow one_lt_two hFpos, heq]
  linarith

end Erdos1162
