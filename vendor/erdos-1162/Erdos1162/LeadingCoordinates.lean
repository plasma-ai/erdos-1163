module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Leading coordinates.

Coordinates on a vector space `V` are a linear map `C : V →ₗ[k] ι → k` to the
functions on a finite linearly ordered set `ι` of positions. The leading position
of a vector of `ι → k` is the last position at which it is nonzero, and the
leading coordinate of `x` under `C` is the leading position of `C x`. Cancelling
a common leading entry lowers it, vectors with distinct leading coordinates are
linearly independent, and for injective coordinates the leading coordinates
attained in a subspace number exactly its dimension. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

variable {ι k V : Type*}

section Position

variable [LT ι] [Zero k]

/-- `a` is the leading position of `v`: the entry of `v` at `a` is nonzero and
every later entry vanishes. -/
structure IsLeadingPosition (v : ι → k) (a : ι) : Prop where
  /-- The entry at the leading position is nonzero. -/
  apply_ne_zero : v a ≠ 0
  /-- Every entry after the leading position vanishes. -/
  apply_eq_zero_of_lt : ∀ ⦃c : ι⦄, a < c → v c = 0

/-- The two conditions defining a leading position. -/
theorem isLeadingPosition_iff {v : ι → k} {a : ι} :
    IsLeadingPosition v a ↔ v a ≠ 0 ∧ ∀ c, a < c → v c = 0 :=
  ⟨fun h => ⟨h.apply_ne_zero, fun _ hc => h.apply_eq_zero_of_lt hc⟩,
    fun h => ⟨h.1, h.2⟩⟩

/-- A vector with a leading position is nonzero. -/
theorem IsLeadingPosition.ne_zero {v : ι → k} {a : ι} (h : IsLeadingPosition v a) : v ≠ 0 :=
  fun hv => h.apply_ne_zero (congrFun hv a)

end Position

section LinearOrder

variable [LinearOrder ι] [Zero k] {v : ι → k} {a b : ι}

/-- A vector has at most one leading position. -/
theorem IsLeadingPosition.unique (ha : IsLeadingPosition v a) (hb : IsLeadingPosition v b) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (ha.apply_eq_zero_of_lt h) hb.apply_ne_zero
  · exact h
  · exact absurd (hb.apply_eq_zero_of_lt h) ha.apply_ne_zero

/-- Every nonzero entry of a vector lies at or before its leading position. -/
theorem IsLeadingPosition.le_of_apply_ne_zero (h : IsLeadingPosition v a) {c : ι}
    (hc : v c ≠ 0) : c ≤ a :=
  not_lt.mp fun hac => hc (h.apply_eq_zero_of_lt hac)

/-- The leading position of a vector is the largest element of its support. -/
theorem isLeadingPosition_iff_isGreatest :
    IsLeadingPosition v a ↔ IsGreatest {c | v c ≠ 0} a :=
  ⟨fun h => ⟨h.apply_ne_zero, fun _ hc => h.le_of_apply_ne_zero hc⟩,
    fun h => ⟨h.1, fun _ hac =>
      Classical.byContradiction fun hc => absurd hac (not_lt.mpr (h.2 hc))⟩⟩

variable [Finite ι]

/-- A nonzero vector has a leading position, the largest element of its support. -/
theorem exists_isLeadingPosition (hv : v ≠ 0) : ∃ a, IsLeadingPosition v a := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hv
  obtain ⟨a, ha, hmax⟩ := (Finset.univ.filter fun c => v c ≠ 0).exists_max_image id
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  refine ⟨a, (Finset.mem_filter.mp ha).2, fun c hac => Classical.byContradiction fun hc => ?_⟩
  exact absurd (hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)) (not_le.mpr hac)

/-- A vector has a leading position exactly when it is nonzero. -/
theorem exists_isLeadingPosition_iff : (∃ a, IsLeadingPosition v a) ↔ v ≠ 0 :=
  ⟨fun ⟨_, h⟩ => h.ne_zero, exists_isLeadingPosition⟩

/-- A nonzero vector has a unique leading position. -/
theorem existsUnique_isLeadingPosition (hv : v ≠ 0) : ∃! a, IsLeadingPosition v a :=
  let ⟨a, ha⟩ := exists_isLeadingPosition hv
  ⟨a, ha, fun _ hb => hb.unique ha⟩

/-- A nonzero vector whose entries vanish from `a` on has its leading position
before `a`. -/
theorem exists_lt_isLeadingPosition (hv : v ≠ 0) (h : ∀ c, a ≤ c → v c = 0) :
    ∃ c < a, IsLeadingPosition v c := by
  obtain ⟨c, hc⟩ := exists_isLeadingPosition hv
  exact ⟨c, not_le.mp fun hac => hc.apply_ne_zero (h c hac), hc⟩

end LinearOrder

section Elimination

variable [LinearOrder ι] [Finite ι] [Field k] {v w : ι → k} {a : ι}

/-- Cancelling the common leading entry of two vectors with the same leading
position leaves either zero or a vector with an earlier leading position. -/
theorem IsLeadingPosition.exists_lt_isLeadingPosition_sub_smul (hv : IsLeadingPosition v a)
    (hw : IsLeadingPosition w a) (h : w - (w a / v a) • v ≠ 0) :
    ∃ c < a, IsLeadingPosition (w - (w a / v a) • v) c := by
  refine exists_lt_isLeadingPosition h fun c hac => ?_
  rcases hac.eq_or_lt with rfl | hac
  · simp [div_mul_cancel₀ _ hv.apply_ne_zero]
  · simp [hv.apply_eq_zero_of_lt hac, hw.apply_eq_zero_of_lt hac]

end Elimination

section Coordinate

variable [Semiring k] [AddCommMonoid V] [Module k V]

/-- `a` is the leading coordinate of `x` under the coordinates `C`: it is the
leading position of `C x`. -/
def IsLeadingCoordinate [LT ι] (C : V →ₗ[k] ι → k) (x : V) (a : ι) : Prop :=
  IsLeadingPosition (C x) a

variable {C : V →ₗ[k] ι → k} {x y : V} {a b : ι}

section LT

variable [LT ι]

/-- A leading coordinate of `x` is by definition a leading position of `C x`. -/
theorem isLeadingCoordinate_iff_isLeadingPosition :
    IsLeadingCoordinate C x a ↔ IsLeadingPosition (C x) a :=
  Iff.rfl

/-- The two conditions defining a leading coordinate. -/
theorem isLeadingCoordinate_iff :
    IsLeadingCoordinate C x a ↔ C x a ≠ 0 ∧ ∀ c, a < c → C x c = 0 :=
  isLeadingPosition_iff

/-- Whether `a` is the leading coordinate of `x` depends on `x` only through `C x`. -/
theorem isLeadingCoordinate_congr (h : C x = C y) :
    IsLeadingCoordinate C x a ↔ IsLeadingCoordinate C y a := by
  rw [isLeadingCoordinate_iff_isLeadingPosition, isLeadingCoordinate_iff_isLeadingPosition, h]

namespace IsLeadingCoordinate

/-- The entry at the leading coordinate is nonzero. -/
theorem apply_ne_zero (h : IsLeadingCoordinate C x a) : C x a ≠ 0 :=
  IsLeadingPosition.apply_ne_zero h

/-- Every entry after the leading coordinate vanishes. -/
theorem apply_eq_zero_of_lt (h : IsLeadingCoordinate C x a) {c : ι} (hc : a < c) :
    C x c = 0 :=
  IsLeadingPosition.apply_eq_zero_of_lt h hc

/-- A vector with a leading coordinate is nonzero. -/
theorem ne_zero (h : IsLeadingCoordinate C x a) : x ≠ 0 := by
  rintro rfl
  exact IsLeadingPosition.ne_zero h (map_zero C)

end IsLeadingCoordinate

end LT

section LinearOrder

variable [LinearOrder ι]

/-- A vector has at most one leading coordinate. -/
theorem IsLeadingCoordinate.unique (ha : IsLeadingCoordinate C x a)
    (hb : IsLeadingCoordinate C x b) : a = b :=
  IsLeadingPosition.unique ha hb

variable [Finite ι]

/-- A vector whose coordinate vector `C x` is nonzero has a unique leading coordinate. -/
theorem existsUnique_isLeadingCoordinate (h : C x ≠ 0) : ∃! a, IsLeadingCoordinate C x a :=
  existsUnique_isLeadingPosition h

end LinearOrder

end Coordinate

section InjectiveCoordinate

variable [LinearOrder ι] [Finite ι] [Field k] [AddCommGroup V] [Module k V]
  {C : V →ₗ[k] ι → k} {x y : V} {a : ι}

/-- Under injective coordinates every nonzero vector has a unique leading coordinate. -/
theorem existsUnique_isLeadingCoordinate_of_injective (hC : Function.Injective C) (hx : x ≠ 0) :
    ∃! a, IsLeadingCoordinate C x a :=
  existsUnique_isLeadingCoordinate fun h => hx (hC (h.trans (map_zero C).symm))

/-- Under injective coordinates, cancelling the common leading entry of two
vectors with the same leading coordinate leaves either zero or a vector with an
earlier leading coordinate. -/
theorem IsLeadingCoordinate.exists_lt_isLeadingCoordinate_sub_smul (hC : Function.Injective C)
    (hx : IsLeadingCoordinate C x a) (hy : IsLeadingCoordinate C y a)
    (hz : y - (C y a / C x a) • x ≠ 0) :
    ∃ c < a, IsLeadingCoordinate C (y - (C y a / C x a) • x) c := by
  have hCz : C y - (C y a / C x a) • C x ≠ 0 := by
    rw [← map_smul, ← map_sub]
    exact fun h => hz (hC (h.trans (map_zero C).symm))
  obtain ⟨c, hc, h⟩ := IsLeadingPosition.exists_lt_isLeadingPosition_sub_smul hx hy hCz
  refine ⟨c, hc, ?_⟩
  rwa [isLeadingCoordinate_iff_isLeadingPosition, map_sub, map_smul]

end InjectiveCoordinate

section LeadingSet

variable [Semiring k] [AddCommMonoid V] [Module k V] [LT ι] [Fintype ι] (C : V →ₗ[k] ι → k)

open scoped Classical in
/-- The leading set of a subspace: the positions that are the leading
coordinate of some vector of the subspace. -/
noncomputable def leadingSet (S : Submodule k V) : Finset ι :=
  Finset.univ.filter fun a => ∃ x ∈ S, IsLeadingCoordinate C x a

variable {C}

/-- A position lies in the leading set of `S` iff it is the leading coordinate of
some vector of `S`. -/
@[simp]
theorem mem_leadingSet {S : Submodule k V} {a : ι} :
    a ∈ leadingSet C S ↔ ∃ x ∈ S, IsLeadingCoordinate C x a := by
  simp [leadingSet]

/-- A larger subspace has a larger leading set. -/
theorem leadingSet_mono {S T : Submodule k V} (h : S ≤ T) :
    leadingSet C S ⊆ leadingSet C T := by
  intro a ha
  obtain ⟨x, hx, hxa⟩ := mem_leadingSet.mp ha
  exact mem_leadingSet.mpr ⟨x, h hx, hxa⟩

end LeadingSet

section Dimension

variable [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V] {C : V →ₗ[k] ι → k}

/-- Vectors with pairwise distinct leading coordinates are linearly independent. -/
theorem linearIndependent_of_isLeadingCoordinate {β : Type*} {f : β → V} {p : β → ι}
    (hp : Function.Injective p) (hf : ∀ i, IsLeadingCoordinate C (f i) (p i)) :
    LinearIndependent k f := by
  classical
  rw [linearIndependent_iff']
  intro s g hs i hi
  by_contra hgi
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => g i ≠ 0).exists_max_image p
    ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  rw [Finset.mem_filter] at hj
  have h : C (∑ i ∈ s, g i • f i) (p j) = 0 := by rw [hs, map_zero, Pi.zero_apply]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j hj.1] at h
  · rw [map_smul, Pi.smul_apply, smul_eq_mul] at h
    exact mul_ne_zero hj.2 (hf j).apply_ne_zero h
  · intro l hl hlj
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hg : g l = 0
    · rw [hg, zero_mul]
    · have hlt := lt_of_le_of_ne (hmax l (Finset.mem_filter.mpr ⟨hl, hg⟩)) (hp.ne hlj)
      rw [(hf l).apply_eq_zero_of_lt hlt, mul_zero]

variable [Fintype ι]

/-- Under injective coordinates the leading set of a subspace has as many
elements as the dimension of the subspace. -/
theorem card_leadingSet (hC : Function.Injective C) (S : Submodule k V) :
    (leadingSet C S).card = Module.finrank k S := by
  have : FiniteDimensional k V := FiniteDimensional.of_injective C hC
  apply le_antisymm
  · have hx (a : leadingSet C S) : ∃ x : S, IsLeadingCoordinate C x a := by
      obtain ⟨x, hx, hxa⟩ := mem_leadingSet.mp a.2
      exact ⟨⟨x, hx⟩, hxa⟩
    choose f hf using hx
    have hli : LinearIndependent k (S.subtype ∘ f) :=
      linearIndependent_of_isLeadingCoordinate Subtype.val_injective hf
    rw [← Fintype.card_coe]
    exact (LinearIndependent.of_comp S.subtype hli).fintype_card_le_finrank
  · let φ : S →ₗ[k] leadingSet C S → k :=
      LinearMap.funLeft k k Subtype.val ∘ₗ C ∘ₗ S.subtype
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hne
      have hCx : C x ≠ 0 := fun h => hne (Subtype.ext (hC (h.trans (map_zero C).symm)))
      obtain ⟨a, ha⟩ := exists_isLeadingPosition hCx
      have hmem : a ∈ leadingSet C S := mem_leadingSet.mpr ⟨x, x.2, ha⟩
      exact ha.apply_ne_zero (congrFun hx ⟨a, hmem⟩)
    have h := LinearMap.finrank_le_finrank_of_injective hφ
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

end Dimension

end Erdos1162
