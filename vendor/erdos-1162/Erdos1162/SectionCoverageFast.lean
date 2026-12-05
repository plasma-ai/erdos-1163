module

public import Erdos1162.SectionCoverage

/-!
# Boolean checking of section blocks

Provides `SectionBlock.check`, a Boolean check of a section block against a list of large masks,
with soundness `SectionBlock.check_sound`, and `all_decide_sound`, which turns a Boolean traversal
of a list into a proof for each member. This avoids a dependent decision procedure over the list of
large masks.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

/-- Use an ordinary Boolean traversal for a list of local decisions. -/
theorem all_decide_sound {α : Type} {p : α → Prop} [DecidablePred p]
    {l : List α} (h : l.all (fun a => decide (p a)) = true) :
    ∀ a ∈ l, p a := by
  intro a ha
  exact of_decide_eq_true ((List.all_eq_true.mp h) a ha)

/-- Compute each block as a Boolean, avoiding a dependent decision tree for its
list of large masks. -/
def SectionBlock.check (largeMasks : List Mask) (block : SectionBlock) : Bool :=
  block.outcomes.all (fun c => decide (c.2.checked block.ambient c.1)) &&
    largeMasks.all (fun nm =>
      (nm &&& block.ambient != nm) || block.outcomes.any (fun c => c.1 == nm))

theorem SectionBlock.check_sound (largeMasks : List Mask) (block : SectionBlock)
    (h : block.check largeMasks = true) : block.checked largeMasks := by
  simp only [SectionBlock.check, Bool.and_eq_true] at h
  obtain ⟨hlocal, hcover⟩ := h
  refine ⟨all_decide_sound hlocal, ?_⟩
  intro nm hn hsub
  have hh := (List.all_eq_true.mp hcover) nm hn
  have he : block.outcomes.any (fun c => c.1 == nm) = true := by
    simpa [hsub] using hh
  obtain ⟨candidate, hc, heq⟩ := List.any_eq_true.mp he
  exact List.mem_map.mpr ⟨candidate, hc, beq_iff_eq.mp heq⟩

end Erdos1162.TreeSylowEight
