module

public import Erdos1162.ActualNormalWordHistory

/-!
# Greedy choice of the normal word order

For a subdirect subgroup `H` of `∏ F i` and a score on the normal subgroups of each factor,
`priority` rates each factor by its isolated normal subgroup in the surviving word, and `chosenList`
is a greedy peeling by this priority (`chosenPlan`). `chosenOrder` reads the resulting head-first
order from `H` itself, and `chosenOrder_maximum` shows that every chosen head has maximal priority
among the factors still present. `chosenKey` records the order with its isolated kernels.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Classical

namespace Erdos1162.ActualNormalWordHistory


variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

/-- A local priority depends on the original factor and its actual isolated
normal subgroup in the surviving word. -/
def priority (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) (i : Fin t) (S : Finset (Fin t)) : ℝ :=
  score i ⟨isolated F H S i,isolated_normal F H S i⟩

def chosenList (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) : List (Fin t) :=
  (exists_isGreedyPeeling (priority F score H) Finset.univ).choose

theorem chosenPlan (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) : IsGreedyPeeling (priority F score H) Finset.univ (chosenList F score H) :=
  (exists_isGreedyPeeling (priority F score H) Finset.univ).choose_spec

theorem plan_length {ρ : Fin t → Finset (Fin t) → ℝ} {l : List (Fin t)}
    (h : IsGreedyPeeling ρ Finset.univ l) : t = l.length := by
  simpa only [Finset.card_univ,Fintype.card_fin] using h.length_eq.symm

/-- Unlike the prefix tableau, the normal word is ordered head first. -/
def headOrder {ρ : Fin t → Finset (Fin t) → ℝ} {l : List (Fin t)}
    (h : IsGreedyPeeling ρ Finset.univ l) : Equiv.Perm (Fin t) :=
  (finCongr (plan_length h)).trans
    (List.Nodup.getEquivOfForallMemList l (IsGreedyPeeling.nodup h)
      (fun i => List.mem_toFinset.mp (by rw [h.toFinset_eq]; simp)))

theorem headOrder_apply {ρ : Fin t → Finset (Fin t) → ℝ} {l : List (Fin t)}
    (h : IsGreedyPeeling ρ Finset.univ l) (i : Fin t) :
    headOrder h i = l[i.val]'(plan_length h ▸ i.isLt) := rfl

/-- The actual set retained at a chosen position is the tail of the same plan. -/
theorem laterLabels_headOrder_eq_drop {ρ : Fin t → Finset (Fin t) → ℝ}
    {l : List (Fin t)} (h : IsGreedyPeeling ρ Finset.univ l) (m : ℕ) :
    laterLabels (headOrder h) m = (l.drop m).toFinset := by
  ext i
  rw [mem_laterLabels,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · intro hi
    let j := (headOrder h).symm i
    have hj : j.val < l.length := plan_length h ▸ j.isLt
    change m ≤ j.val at hi
    have hd : j.val-m < (l.drop m).length := by rw [List.length_drop]; omega
    refine ⟨j.val-m,hd,?_⟩
    rw [List.getElem_drop]
    have hmi : m+(j.val-m) = j.val := by omega
    simpa only [hmi,headOrder_apply] using (headOrder h).apply_symm_apply i
  · rintro ⟨k,hk,hki⟩
    have hmk : m+k < l.length := by rw [List.length_drop] at hk; omega
    let j : Fin t := ⟨m+k,plan_length h ▸ hmk⟩
    have he : headOrder h j = i := by
      rw [headOrder_apply]
      simpa only [j,List.getElem_drop] using hki
    have hji : (headOrder h)⁻¹ i = j := by rw [← he,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
    rw [hji]
    change m ≤ m+k
    omega

/-- The selected order is obtained from the subdirect subgroup itself. -/
def chosenOrder (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) : Equiv.Perm (Fin t) :=
  headOrder (chosenPlan F score H)

/-- Every chosen head has maximal priority among the factors still present. -/
theorem chosenOrder_maximum (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) (m : Fin t) {i : Fin t}
    (hi : i ∈ laterLabels (chosenOrder F score H) m.val) :
    priority F score H i (laterLabels (chosenOrder F score H) m.val) ≤
      priority F score H (chosenOrder F score H m) (laterLabels (chosenOrder F score H) m.val) := by
  let h := chosenPlan F score H
  change i ∈ laterLabels (headOrder h) m.val at hi
  change priority F score H i (laterLabels (headOrder h) m.val) ≤
    priority F score H (headOrder h m) (laterLabels (headOrder h) m.val)
  rw [laterLabels_headOrder_eq_drop] at hi ⊢
  rw [headOrder_apply h m]
  exact h.score_le (plan_length h ▸ m.isLt) hi

/-- A single key records the chosen order and its actual isolated kernels. -/
def chosenKey (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) : Key F :=
  ⟨chosenOrder F score H,historyChainSystem F H (chosenOrder F score H)⟩

end Erdos1162.ActualNormalWordHistory

/-- info: 'Erdos1162.ActualNormalWordHistory.chosenOrder_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ActualNormalWordHistory.chosenOrder_maximum
