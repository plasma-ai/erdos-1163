module

public import Erdos1162.ChosenNormalWordHistory

/-!
# Reordering subdirect families along their history

Defines `reorder`, which permutes the factors of a subdirect family along a relabelling `e`, and
shows it is injective and compatible with isolated kernels and history chain systems
(`isolated_reorder`, `historyChainSystem_reorder`). `reorderHistoryFibre` transports every subgroup
with a fixed history key into one fixed ordered history, and `reorderHistoryFibre_injective` shows
that the transport retains each subgroup.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162.ActualNormalWordHistory


variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]
  (e : Equiv.Perm (Fin t))

/-- Reorder the entire actual subgroup along the original labels. -/
def reorder (H : SubdirectFamily F) : SubdirectFamily (fun i => F (e i)) :=
  ⟨reorderedCopy e H.val, isSubdirect_reorderedCopy H.property e⟩

theorem reorder_injective : Function.Injective (reorder F e) := by
  intro H K h
  exact Subtype.ext (reorderedCopy_injective e (congrArg Subtype.val h))

/-- Reordering carries each surviving set and its isolated kernel to the
same actual factor subgroup. -/
theorem isolated_reorder (H : SubdirectFamily F) (m : ℕ) (i : Fin t) :
    isolated (fun k => F (e k)) (reorder F e H) (laterLabels 1 m) i =
      isolated F H (laterLabels e m) (e i) := by
  have hU : e ⁻¹' {j | j ∉ laterLabels e m ∨ j = e i} = {j | j ∉ laterLabels 1 m ∨ j = i} := by
    ext j
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,mem_laterLabels,Equiv.Perm.inv_def,
      Equiv.symm_apply_apply,inv_one,Equiv.Perm.one_apply,e.injective.eq_iff]
  rw [isolated,isolated,← imageOver_reorderedCopy e H.val i,hU]
  rfl

theorem historyChainSystem_reorder (H : SubdirectFamily F) :
    historyChainSystem (fun i => F (e i)) (reorder F e H) 1 =
      ⟨fun i => (historyChainSystem F H e).chain (e i),
        fun i => (historyChainSystem F H e).monotone_chain (e i)⟩ := by
  apply ChainSystem.ext
  intro i m
  exact isolated_reorder F e H m.val i

/-- Every subgroup with a fixed history key is transported by the same
permutation into one fixed ordered history. The map retains each subgroup. -/
def reorderHistoryFibre (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (q : Key F) (H : {H : SubdirectFamily F // chosenKey F score H = q}) :
    {J : SubdirectFamily (fun i => F (q.1 i)) //
      historyChainSystem (fun i => F (q.1 i)) J 1 =
        ⟨fun i => q.2.chain (q.1 i), fun i => q.2.monotone_chain (q.1 i)⟩} :=
  ⟨reorder F q.1 H.val, by
    have he : chosenOrder F score H.val = q.1 := congrArg Prod.fst H.property
    have hr : historyChainSystem F H.val q.1 = q.2 := by
      have hr := congrArg Prod.snd H.property
      change historyChainSystem F H.val (chosenOrder F score H.val) = q.2 at hr
      rwa [he] at hr
    rw [historyChainSystem_reorder,hr]⟩

theorem reorderHistoryFibre_injective (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (q : Key F) : Function.Injective (reorderHistoryFibre F score q) := by
  intro H K h
  apply Subtype.ext
  exact reorder_injective F q.1 (congrArg Subtype.val h)

end Erdos1162.ActualNormalWordHistory

/-- info: 'Erdos1162.ActualNormalWordHistory.reorderHistoryFibre_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ActualNormalWordHistory.reorderHistoryFibre_injective
