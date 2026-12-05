module

public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Coset.Card

/-!
# Labelled layouts of orbit blocks

Defines the positions `OrbitPositions m d` of a layout with `m i` copies of a block of degree `d i`
for each type `i`, the symmetry group `orbitLayoutSymmetries` of local coordinate changes in `N i`
and permutations of copies, and the layouts `OrbitLayout` as cosets. When every `d i` is positive,
`card_orbitLayout_mul` counts layouts by orbit-stabilizer,
`|OrbitLayout|·(∏ i, (m i)!·|N i|^(m i)) = (∑ i, m i·d i)!`, and the point charts `pointCharts`
determine the layout (`pointCharts_eq_of_layout_eq`, `layout_eq_of_pointCharts_eq`).
-/

@[expose] public section

namespace Erdos1162

variable {ι : Type*} (m d : ι → ℕ)

/-- The positions in an unlabelled layout, indexed by orbit type, copy and local point. -/
abbrev OrbitPositions := (i : ι) × Fin (m i) × Fin (d i)

variable (N : ∀ i, Subgroup (Equiv.Perm (Fin (d i))))

/-- Reindex the copies of each type and choose an independent coordinate change in each copy. -/
abbrev OrbitBlockChanges :=
  ∀ i, Equiv.Perm (Fin (m i)) × (Fin (m i) → N i)

/-- Relabel each local block before permuting the occurrences of its orbit type. -/
def reindexBlocks (c : OrbitBlockChanges m d N) : Equiv.Perm (OrbitPositions m d) :=
  Equiv.sigmaCongrRight fun i => (c i).1.prodShear fun j => (c i).2 j

/-- The within-block changes and permutations of identical occurrences on the common point set. -/
def orbitLayoutSymmetries : Subgroup (Equiv.Perm (OrbitPositions m d)) where
  carrier := Set.range (reindexBlocks m d N)
  one_mem' := ⟨fun _ => (1, fun _ => 1), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun i => ((c i).1 * (b i).1, fun j => (c i).2 ((b i).1 j) * (b i).2 j), ?_⟩
    exact Equiv.ext fun ⟨_, _, _⟩ => rfl
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun i => ((c i).1⁻¹, fun j => ((c i).2 ((c i).1.symm j))⁻¹), ?_⟩
    exact Equiv.ext fun ⟨_, _, _⟩ => rfl

private theorem reindexBlocks_injective (hd : ∀ i, 0 < d i) :
    Function.Injective (reindexBlocks m d N) := by
  intro c b he
  have h (i : ι) (j : Fin (m i)) (x : Fin (d i)) :
      ((c i).1 j, ((c i).2 j : Equiv.Perm _) x) =
        ((b i).1 j, ((b i).2 j : Equiv.Perm _) x) := by
    have hpoint := DFunLike.congr_fun he (⟨i, j, x⟩ : OrbitPositions m d)
    change Sigma.mk i _ = Sigma.mk i _ at hpoint
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpoint).2
  funext i
  apply Prod.ext
  · exact Equiv.ext fun j => congrArg Prod.fst (h i j ⟨0, hd i⟩)
  · funext j
    exact Subtype.ext (Equiv.ext fun x => congrArg Prod.snd (h i j x))

/-- A layout is a labelling of all positions modulo the allowed changes of block coordinates. -/
abbrev OrbitLayout := Equiv.Perm (OrbitPositions m d) ⧸ orbitLayoutSymmetries m d N

/-- Orbit-stabilizer count for a labelled block layout. Each type contributes one
factorial for permuting its copies and one local symmetry factor per copy. -/
theorem card_orbitLayout_mul [Fintype ι] (hd : ∀ i, 0 < d i) :
    Nat.card (OrbitLayout m d N) * (∏ i, (m i).factorial * Nat.card (N i) ^ m i) =
      (∑ i, m i * d i).factorial := by
  have hcard : Nat.card (orbitLayoutSymmetries m d N) =
      ∏ i, (m i).factorial * Nat.card (N i) ^ m i := by
    change Nat.card (Set.range (reindexBlocks m d N)) = _
    rw [Nat.card_range_of_injective (reindexBlocks_injective m d N hd)]
    simp only [OrbitBlockChanges, Nat.card_pi, Nat.card_prod, Nat.card_perm, Nat.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_perm]
  simp only [OrbitPositions, Nat.card_sigma, Nat.card_prod, Nat.card_fin]

/-- For each orbit type, record every admissible local chart into the labelled points. -/
def pointCharts (p : Equiv.Perm (OrbitPositions m d)) (i : ι) :
    Set (Fin (d i) → OrbitPositions m d) :=
  Set.range (fun t : Fin (m i) × N i => fun x => p ⟨i, t.1, (t.2 : Equiv.Perm _) x⟩)

private theorem pointCharts_mul {p q : Equiv.Perm (OrbitPositions m d)}
    (hq : q ∈ orbitLayoutSymmetries m d N) (i : ι) :
    pointCharts m d N (p * q) i ⊆ pointCharts m d N p i := by
  obtain ⟨c, rfl⟩ := hq
  rintro _ ⟨⟨j, a⟩, rfl⟩
  exact ⟨⟨(c i).1 j, (c i).2 j * a⟩, rfl⟩

/-- Changing the representative labelling preserves all admissible charts. -/
theorem pointCharts_eq_of_layout_eq {p q : Equiv.Perm (OrbitPositions m d)}
    (h : (p : OrbitLayout m d N) = q) : pointCharts m d N p = pointCharts m d N q := by
  funext i
  apply Set.Subset.antisymm
  · simpa only [mul_inv_cancel_left] using
      pointCharts_mul m d N (p := q) (QuotientGroup.eq.mp h.symm) i
  · simpa only [mul_inv_cancel_left] using
      pointCharts_mul m d N (p := p) (QuotientGroup.eq.mp h) i

/-- The chart sets also determine the layout when each orbit type has positive degree. -/
theorem layout_eq_of_pointCharts_eq (hd : ∀ i, 0 < d i)
    {p q : Equiv.Perm (OrbitPositions m d)} (h : pointCharts m d N p = pointCharts m d N q) :
    (p : OrbitLayout m d N) = q := by
  have hchart (i : ι) (j : Fin (m i)) :
      ∃ c : Fin (m i) × N i, ∀ x : Fin (d i),
        p ⟨i, c.1, (c.2 : Equiv.Perm _) x⟩ = q ⟨i, j, x⟩ := by
    have hmem : (fun x => q ⟨i, j, x⟩) ∈ pointCharts m d N q i := ⟨⟨j, 1⟩, rfl⟩
    rw [← h] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, congrFun hc⟩
  choose c hc using hchart
  have hinj (i : ι) : Function.Injective (fun j => (c i j).1) := by
    intro j k hjk
    change (c i j).1 = (c i k).1 at hjk
    let x : Fin (d i) := ⟨0, hd i⟩
    let y := ((c i k).2 : Equiv.Perm _).symm (((c i j).2 : Equiv.Perm _) x)
    have hpoint : q ⟨i, j, x⟩ = q ⟨i, k, y⟩ := by
      rw [← hc, ← hc, hjk]
      simp [y]
    have hpair : (j, x) = (k, y) := eq_of_heq (Sigma.mk.inj_iff.mp (q.injective hpoint)).2
    exact congrArg Prod.fst hpair
  let b (i : ι) : Equiv.Perm (Fin (m i)) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj i))
  apply QuotientGroup.eq.mpr
  refine ⟨fun i => (b i, fun j => (c i j).2), ?_⟩
  apply Equiv.ext
  rintro ⟨i, j, x⟩
  exact p.eq_symm_apply.mpr (hc i j x)

end Erdos1162
