module

public import Erdos1162.AbelianQuotientWord
public import Erdos1162.BinaryPositiveEpimorphism
public import Erdos1162.SupportedSubgroup
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-! Fully projected sets of nonabelian coordinates of a subgroup of a direct product. -/

@[expose] public section

namespace Erdos1162

open BinaryPositiveEpimorphism

variable {t : ℕ} {V : Fin t → Type} [∀ i, Group (V i)]
variable (A : Subgroup (∀ i, V i))

/-- A set of coordinates is independent and nonabelian if its factors are nonabelian
and restriction of the subgroup onto their product is surjective. -/
def IsIndependentNonabelian (T : Finset (Fin t)) : Prop :=
  (∀ i ∈ T, ¬ AbelianQuotientWord.IsAbelian V i) ∧ Function.Surjective (finsetRestrictHom V A T)

/-- An independent nonabelian set is maximal if it has largest cardinality. -/
def IsMaximalIndependentNonabelian (T : Finset (Fin t)) : Prop :=
  IsIndependentNonabelian A T ∧
    ∀ S : Finset (Fin t), IsIndependentNonabelian A S → S.card ≤ T.card

/-- Every subgroup of a product with finitely many coordinates has a maximal
independent nonabelian set. -/
theorem exists_isMaximalIndependentNonabelian :
    ∃ T : Finset (Fin t), IsMaximalIndependentNonabelian A T := by
  classical
  let P := Finset.univ.filter (IsIndependentNonabelian A)
  have h₀ : (∅ : Finset (Fin t)) ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨by simp, fun w => ⟨1, ?_⟩⟩
    funext i
    exact (Finset.notMem_empty i.val i.property).elim
  obtain ⟨T, hT, hmax⟩ := P.exists_max_image Finset.card ⟨∅, h₀⟩
  exact ⟨T, (Finset.mem_filter.mp hT).2,
    fun S hS => hmax S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩

/-- Outside a maximal independent set, a nonabelian coordinate receives a proper
image of every subgroup in the kernel of restriction to the set. -/
theorem map_coordinateProjection_ne_top_of_isMaximalIndependentNonabelian
    {T : Finset (Fin t)} (hT : IsMaximalIndependentNonabelian A T) {i : Fin t} (hi : i ∉ T)
    (hVi : ¬ AbelianQuotientWord.IsAbelian V i) (M : Subgroup A) (hM : M ≤ (finsetRestrictHom V A T).ker) :
    M.map (coordinateProjection A i) ≠ ⊤ := by
  classical
  intro h
  have hS : IsIndependentNonabelian A (insert i T) := by
    constructor
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hVi
      · exact hT.1.1 j hj
    · intro w
      let i' : (↑(insert i T) : Set (Fin t)) := ⟨i, Finset.mem_insert_self _ _⟩
      obtain ⟨a, ha⟩ := hT.1.2
        (fun j : T => w ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
      have hw : w i' * (coordinateProjection A i a)⁻¹ ∈ M.map (coordinateProjection A i) := by
        rw [h]
        exact Subgroup.mem_top _
      obtain ⟨y, hy, hyi⟩ := hw
      have hyT := MonoidHom.mem_ker.mp (hM hy)
      refine ⟨y * a, ?_⟩
      funext j
      rcases j with ⟨j, hj⟩
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · change coordinateProjection A _ (y * a) = w i'
        rw [map_mul, hyi, inv_mul_cancel_right]
      · have hya : coordinateProjection A j y = 1 := congrFun hyT ⟨j, hjT⟩
        have haa : coordinateProjection A j a = w ⟨j, hj⟩ := congrFun ha ⟨j, hjT⟩
        change coordinateProjection A j (y * a) = w ⟨j, hj⟩
        rw [map_mul, hya, one_mul, haa]
  have hcard := hT.2 _ hS
  rw [Finset.card_insert_of_notMem hi] at hcard
  omega

end Erdos1162
