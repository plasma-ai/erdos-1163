module

public import Erdos1162.SupportedSubgroup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Index

/-! The support filtration and the tableau of a subgroup of a product of numbered groups.

For a subgroup `S` of a product `∏ k, A k` over `k < t`, the support filtration `S_{<m}` is the
subgroup of the elements of `S` whose coordinates at `k ≥ m` are trivial. It increases from the
trivial subgroup at `m = 0` to `S` at `m = t`, and the elements of `S_{<k+1}` with trivial
coordinate `k` are those of `S_{<k}`. The tableau entry `T_{k,j}(S)` is the image of `S_{<k+1}` in
coordinate `j`, and the leading image `L_k(S) = T_{k,k}(S)` is normal when `S` is subdirect. The
order of `S_{<m}` is the product of the orders of the leading images `L_j(S)` with `j < m`. A set
of elements of a subdirect `S` normally generates `S` when, for every `k`, the coordinates at `k`
of its elements in `S_{<k+1}` normally generate `L_k(S)`. -/

@[expose] public section

namespace Erdos1162

open Subgroup

variable {t : ℕ} {A : Fin t → Type*} [∀ k, Group (A k)]

/-- The support filtration `S_{<m}`: the subgroup of the elements of `S` whose coordinates at the
indices `k ≥ m` are trivial, that is, the elements supported on `[m] = {k | k < m}`. -/
def supportFiltration (S : Subgroup (∀ k, A k)) (m : ℕ) : Subgroup S :=
  supportedSubgroup S {k | (k : ℕ) < m}

/-- The step `S_{<m}` of the support filtration is normal in `S`. -/
instance supportFiltration_normal (S : Subgroup (∀ k, A k)) (m : ℕ) :
    (supportFiltration S m).Normal :=
  supportedSubgroup_normal S _

/-- An element of `S` lies in `S_{<m}` exactly when its coordinates at the indices `k ≥ m` are
trivial. -/
theorem mem_supportFiltration {S : Subgroup (∀ k, A k)} {m : ℕ} {s : S} :
    s ∈ supportFiltration S m ↔ ∀ k : Fin t, m ≤ k → (s : ∀ k, A k) k = 1 := by
  simp [supportFiltration, mem_supportedSubgroup]

/-- The first step `S_{<0}` of the support filtration is trivial. -/
@[simp]
theorem supportFiltration_zero (S : Subgroup (∀ k, A k)) : supportFiltration S 0 = ⊥ := by
  ext s
  rw [mem_supportFiltration, mem_bot]
  constructor
  · intro h
    exact Subtype.ext (funext fun k => h k (Nat.zero_le _))
  · rintro rfl k -
    rfl

/-- The step `S_{<m}` of the support filtration is all of `S` when `m ≥ t`. -/
theorem supportFiltration_eq_top_of_le (S : Subgroup (∀ k, A k)) {m : ℕ} (hm : t ≤ m) :
    supportFiltration S m = ⊤ := by
  ext s
  simp only [mem_supportFiltration, mem_top, iff_true]
  intro k hk
  exact absurd k.2 (by omega)

/-- The support filtration is increasing. -/
theorem supportFiltration_mono (S : Subgroup (∀ k, A k)) : Monotone (supportFiltration S) :=
  fun _ _ hm => supportedSubgroup_mono S fun _ hk => lt_of_lt_of_le hk hm

/-- Each step of the support filtration lies in the next: `S_{<m} ≤ S_{<m+1}`. -/
theorem supportFiltration_le_succ (S : Subgroup (∀ k, A k)) (m : ℕ) :
    supportFiltration S m ≤ supportFiltration S (m + 1) :=
  supportFiltration_mono S m.le_succ

/-- The elements of `S_{<k+1}` with trivial coordinate `k` are those of `S_{<k}`:
`S_{<k+1} ⊓ ker p_k = S_{<k}`. -/
theorem supportFiltration_succ_inf_ker (S : Subgroup (∀ k, A k)) (k : Fin t) :
    supportFiltration S (k + 1) ⊓ (coordinateProjection S k).ker = supportFiltration S k := by
  ext s
  simp only [mem_inf, mem_supportFiltration, MonoidHom.mem_ker, coordinateProjection_apply]
  constructor
  · rintro ⟨h, hk⟩ j hj
    rcases hj.eq_or_lt with hj | hj
    · rwa [← Fin.ext hj]
    · exact h j hj
  · intro h
    exact ⟨fun j hj => h j (by omega), h k le_rfl⟩

/-- The tableau entry `T_{k,j}(S) = p_j(S_{<k+1})`: the image in coordinate `j` of the elements
of `S` supported on the coordinates up to `k`. -/
def tableauEntry (S : Subgroup (∀ k, A k)) (k j : Fin t) : Subgroup (A j) :=
  (supportFiltration S (k + 1)).map (coordinateProjection S j)

/-- The tableau entry `T_{k,j}(S)` is the image `Λ_j([k+1])` over the coordinates up to `k`. -/
theorem tableauEntry_eq_imageOver (S : Subgroup (∀ k, A k)) (k j : Fin t) :
    tableauEntry S k j = imageOver S j {i | (i : ℕ) < k + 1} :=
  rfl

/-- The tableau entry `T_{k,j}(S)` has one element when `k < j`: the elements of `S_{<k+1}` have
trivial coordinate `j`. -/
theorem card_tableauEntry_eq_one_of_lt (S : Subgroup (∀ k, A k)) {k j : Fin t} (hkj : k < j) :
    Nat.card (tableauEntry S k j) = 1 := by
  have : tableauEntry S k j = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨s, hs, rfl⟩
    exact mem_supportFiltration.mp hs j (by rw [Fin.lt_def] at hkj; omega)
  rw [this, card_bot]

/-- The leading image `L_k(S) = T_{k,k}(S) = p_k(S_{<k+1})`. -/
def leadingImage (S : Subgroup (∀ k, A k)) (k : Fin t) : Subgroup (A k) :=
  tableauEntry S k k

/-- The leading image `L_k(S)` is the image of `S_{<k+1}` under the coordinate projection at
`k`. -/
theorem leadingImage_eq_map (S : Subgroup (∀ k, A k)) (k : Fin t) :
    leadingImage S k = (supportFiltration S (k + 1)).map (coordinateProjection S k) :=
  rfl

/-- The leading images of a subdirect subgroup are normal. -/
theorem IsSubdirect.normal_leadingImage {S : Subgroup (∀ k, A k)} (hS : IsSubdirect S)
    (k : Fin t) :
    (leadingImage S k).Normal :=
  imageOver_normal (hS k) _

/-- The order of `S_{<k+1}` is the order of `S_{<k}` times the order of the leading image
`L_k(S)`. -/
theorem card_supportFiltration_succ (S : Subgroup (∀ k, A k)) (k : Fin t) :
    Nat.card (supportFiltration S (k + 1)) =
      Nat.card (supportFiltration S k) * Nat.card (leadingImage S k) := by
  let f := (coordinateProjection S k).domRestrict (supportFiltration S (k + 1))
  have hker : Nat.card f.ker = Nat.card (supportFiltration S k) := by
    rw [MonoidHom.ker_domRestrict, ← inf_subgroupOf_right, inf_comm,
      supportFiltration_succ_inf_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (supportFiltration_le_succ S k)).toEquiv
  rw [← hker, leadingImage_eq_map, ← MonoidHom.domRestrict_range, card_ker_mul_card_range]

/-- The order of `S_{<m}` is the product of the orders of the leading images `L_j(S)` with
`j < m`. -/
theorem card_supportFiltration (S : Subgroup (∀ k, A k)) (m : ℕ) :
    Nat.card (supportFiltration S m) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin t => (j : ℕ) < m), Nat.card (leadingImage S j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < t
    · have hs : Finset.univ.filter (fun j : Fin t => (j : ℕ) < m + 1) =
          Finset.cons ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin t => (j : ℕ) < m)) (by simp) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_cons, Fin.ext_iff]
        omega
      rw [hs, Finset.prod_cons, mul_comm, ← ih]
      exact card_supportFiltration_succ S ⟨m, hm⟩
    · have hs : Finset.univ.filter (fun j : Fin t => (j : ℕ) < m + 1) =
          Finset.univ.filter (fun j : Fin t => (j : ℕ) < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hs, ← ih, supportFiltration_eq_top_of_le S (by omega),
        supportFiltration_eq_top_of_le S (by omega)]

/-- Let `S` be subdirect, and let `X` be a set of elements of `S` such that for every `k` the
coordinates at `k` of the elements of `X` in `S_{<k+1}` normally generate a subgroup of `A k`
containing the leading image `L_k(S)`. Then `X` normally generates `S`. -/
theorem normalClosure_eq_top_of_leadingImage_le {S : Subgroup (∀ k, A k)} (hS : IsSubdirect S)
    {X : Set S}
    (hX : ∀ k : Fin t, leadingImage S k ≤
      normalClosure (coordinateProjection S k '' (X ∩ supportFiltration S (k + 1)))) :
    normalClosure X = ⊤ := by
  suffices h : ∀ m, supportFiltration S m ≤ normalClosure X by
    rw [eq_top_iff, ← supportFiltration_eq_top_of_le S le_rfl]
    exact h t
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < t
    · let k : Fin t := ⟨m, hm⟩
      have hM : (normalClosure X ⊓ supportFiltration S (k + 1)).Normal := inferInstance
      have := hM.map _ (hS k)
      -- The image of `normalClosure X ⊓ S_{<k+1}` at `k` is normal and contains the
      -- generators, so it contains `L_k(S)`.
      have hLk : leadingImage S k ≤
          (normalClosure X ⊓ supportFiltration S (k + 1)).map (coordinateProjection S k) := by
        refine (hX k).trans (normalClosure_le_normal ?_)
        rintro _ ⟨x, ⟨hxX, hxk⟩, rfl⟩
        exact mem_map_of_mem _ ⟨subset_normalClosure hxX, hxk⟩
      intro s hs
      obtain ⟨y, hy, hys⟩ := hLk (mem_map_of_mem _ hs)
      obtain ⟨hyX, hyk⟩ := mem_inf.mp hy
      -- `y⁻¹ * s` lies in `S_{<k+1}` and has trivial coordinate `k`.
      have hys' : y⁻¹ * s ∈ supportFiltration S k := by
        rw [← supportFiltration_succ_inf_ker]
        exact mem_inf.mpr ⟨mul_mem (inv_mem hyk) hs, by rw [MonoidHom.mem_ker, map_mul, map_inv,
          hys, inv_mul_cancel]⟩
      simpa using mul_mem hyX (ih hys')
    · rw [supportFiltration_eq_top_of_le S (not_lt.mp hm)] at ih
      exact le_top.trans ih

end Erdos1162
