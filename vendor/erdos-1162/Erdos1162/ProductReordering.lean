module

public import Erdos1162.SupportFiltration
public import Mathlib.GroupTheory.Nilpotent

/-! Reordering the coordinates of a product of groups.

For a bijection `e : κ ≃ ι` and groups `V i`, the reordering `Φ_e : ∏ i, V i ≃* ∏ k, V (e k)`
sends `x` to the family whose coordinate at `k` is `x (e k)`. The reordered copy of a subgroup
`K ≤ ∏ i, V i` is its image `K^e = Φ_e(K)`. The reordering restricts to an isomorphism from `K`
onto `K^e`, the map `K ↦ K^e` is injective, and it keeps subdirect and nilpotent subgroups
subdirect and nilpotent. It carries the elements of `K` supported on `U` onto the elements of
`K^e` supported on `e⁻¹(U)`, so the images over sets correspond. For a permutation `σ` of
`Fin t` this computes the tableau entries of `K^σ`. -/

@[expose] public section

namespace Erdos1162

open Subgroup

variable {κ ι : Type*} (V : ι → Type*) [∀ i, Group (V i)]

/-- The reordering `Φ_e : ∏ i, V i ≃* ∏ k, V (e k)` along a bijection `e : κ ≃ ι`: the
isomorphism whose value at `x` has coordinate `x (e k)` at `k`. -/
def reordering (e : κ ≃ ι) : (∀ i, V i) ≃* ∀ k, V (e k) where
  toEquiv := (Equiv.piCongrLeft V e).symm
  map_mul' _ _ := rfl

/-- The reordering `Φ_e` sends `x` to the family whose coordinate at `k` is `x (e k)`. -/
@[simp]
theorem reordering_apply (e : κ ≃ ι) (x : ∀ i, V i) (k : κ) : reordering V e x k = x (e k) :=
  rfl

variable {V}

/-- The reordered copy `K^e = Φ_e(K)` of a subgroup `K` of `∏ i, V i` along a bijection
`e : κ ≃ ι`, a subgroup of `∏ k, V (e k)`. -/
def reorderedCopy (e : κ ≃ ι) (K : Subgroup (∀ i, V i)) : Subgroup (∀ k, V (e k)) :=
  K.map (reordering V e : (∀ i, V i) →* ∀ k, V (e k))

/-- An element `y` of `∏ k, V (e k)` lies in the reordered copy `K^e` exactly when
`y k = x (e k)` for every `k` for some `x ∈ K`. -/
theorem mem_reorderedCopy {e : κ ≃ ι} {K : Subgroup (∀ i, V i)} {y : ∀ k, V (e k)} :
    y ∈ reorderedCopy e K ↔ ∃ x ∈ K, ∀ k, x (e k) = y k := by
  simp only [reorderedCopy, mem_map, MonoidHom.coe_ofClass, funext_iff, reordering_apply]

/-- The reordering of an element of `K` lies in the reordered copy `K^e`. -/
theorem reordering_mem_reorderedCopy {e : κ ≃ ι} {K : Subgroup (∀ i, V i)} {x : ∀ i, V i}
    (hx : x ∈ K) : reordering V e x ∈ reorderedCopy e K :=
  mem_map_of_mem _ hx

/-- The reordering restricts to an isomorphism from `K` onto its reordered copy `K^e`. -/
def reorderedCopyEquiv (e : κ ≃ ι) (K : Subgroup (∀ i, V i)) : K ≃* reorderedCopy e K :=
  (reordering V e).subgroupMap K

/-- The isomorphism `K ≃* K^e` sends `h` to the element whose coordinate at `k` is `h (e k)`. -/
@[simp]
theorem reorderedCopyEquiv_apply (e : κ ≃ ι) (K : Subgroup (∀ i, V i)) (h : K) (k : κ) :
    (reorderedCopyEquiv e K h : ∀ k, V (e k)) k = (h : ∀ i, V i) (e k) :=
  rfl

/-- The map `K ↦ K^e` on subgroups is injective. -/
theorem reorderedCopy_injective (e : κ ≃ ι) :
    Function.Injective (reorderedCopy (V := V) e) :=
  map_injective (reordering V e).injective

/-- The reordered copy of a subdirect subgroup is subdirect. -/
theorem isSubdirect_reorderedCopy {K : Subgroup (∀ i, V i)} (hK : IsSubdirect K) (e : κ ≃ ι) :
    IsSubdirect (reorderedCopy e K) := by
  intro k x
  obtain ⟨h, hh⟩ := hK (e k) x
  exact ⟨reorderedCopyEquiv e K h, hh⟩

/-- The reordered copy of a nilpotent subgroup is nilpotent. -/
theorem isNilpotent_reorderedCopy {K : Subgroup (∀ i, V i)} (hK : Group.IsNilpotent K)
    (e : κ ≃ ι) : Group.IsNilpotent (reorderedCopy e K) :=
  Group.nilpotent_of_mulEquiv (reorderedCopyEquiv e K)

/-- Images over sets correspond under reordering: `Λ^{K^e}_k(e⁻¹(U)) = Λ^K_{e k}(U)`. -/
theorem imageOver_reorderedCopy (e : κ ≃ ι) (K : Subgroup (∀ i, V i)) (k : κ) (U : Set ι) :
    imageOver (reorderedCopy e K) k (e ⁻¹' U) = imageOver K (e k) U := by
  ext x
  simp only [mem_imageOver]
  constructor
  · rintro ⟨y, hy, rfl, hU⟩
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    refine ⟨z, hz, rfl, fun i hi => ?_⟩
    have h := hU (e.symm i) (by simpa using hi)
    rw [MonoidHom.coe_ofClass, reordering_apply, Equiv.apply_symm_apply] at h
    exact h
  · rintro ⟨z, hz, rfl, hU⟩
    exact ⟨reordering V e z, reordering_mem_reorderedCopy hz, rfl, fun j hj => hU (e j) hj⟩

/-- For a permutation `σ` of `Fin t`, the tableau entries of the reordered copy `K^σ` are
`T_{k,j}(K^σ) = Λ^K_{σ j}(σ[k+1])`, where `σ[k+1] = {σ 0, …, σ k}`. -/
theorem tableauEntry_reorderedCopy {t : ℕ} {V : Fin t → Type*} [∀ i, Group (V i)]
    (σ : Equiv.Perm (Fin t)) (K : Subgroup (∀ i, V i)) (k j : Fin t) :
    tableauEntry (reorderedCopy σ K) k j = imageOver K (σ j) (σ '' {i | (i : ℕ) < k + 1}) := by
  rw [tableauEntry_eq_imageOver, ← imageOver_reorderedCopy σ K j, Equiv.preimage_image]

end Erdos1162
