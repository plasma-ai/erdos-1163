module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Group

/-! Centres of two quotients.

For a finite group `G` and a normal subgroup `K`, put `L = K ⊓ G'`, where `G'` is the derived
subgroup. The centre of `G ⧸ K` has at most as many elements as the centre of `G ⧸ L`. An element
of `G` that is central modulo `K` is central modulo `L`, because its commutators with all
elements lie both in `K` and in `G'`. Hence the quotient map `G ⧸ L → G ⧸ K` maps the centre of
`G ⧸ L` onto the centre of `G ⧸ K`. -/

@[expose] public section

namespace Erdos1162

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- An element of `G` that is central modulo `K` is central modulo `K ⊓ G'`. -/
private lemma mk_mem_center_quotient_inf_commutator (K : Subgroup G) [K.Normal] {g : G}
    (hg : (g : G ⧸ K) ∈ Subgroup.center (G ⧸ K)) :
    (g : G ⧸ (K ⊓ commutator G)) ∈ Subgroup.center (G ⧸ (K ⊓ commutator G)) := by
  rw [Subgroup.mem_center_iff] at hg ⊢
  intro w
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective w
  have hK := hg (h : G ⧸ K)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hK ⊢
  have hcomm : (h * g)⁻¹ * (g * h) = ⁅g⁻¹, h⁻¹⁆ := by
    rw [commutatorElement_def]
    group
  refine Subgroup.mem_inf.mpr ⟨hK, ?_⟩
  rw [hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For a finite group `G` and a normal subgroup `K`, the centre of `G ⧸ K` has at most as many
elements as the centre of `G ⧸ (K ⊓ G')`, where `G'` is the derived subgroup. -/
theorem card_center_quotient_le_card_center_quotient_inf_commutator [Finite G] (K : Subgroup G)
    [K.Normal] :
    Nat.card (Subgroup.center (G ⧸ K)) ≤
      Nat.card (Subgroup.center (G ⧸ (K ⊓ commutator G))) := by
  -- Lift each central element of `G ⧸ K` to a representative in `G`.
  refine Nat.card_le_card_of_injective
    (fun c => ⟨((c : G ⧸ K).out : G ⧸ (K ⊓ commutator G)),
      mk_mem_center_quotient_inf_commutator K (by rw [QuotientGroup.out_eq']; exact c.2)⟩) ?_
  intro c c' h
  have h' := QuotientGroup.eq.mp (congrArg Subtype.val h)
  apply Subtype.ext
  rw [← QuotientGroup.out_eq' (c : G ⧸ K), ← QuotientGroup.out_eq' (c' : G ⧸ K)]
  exact QuotientGroup.eq.mpr (Subgroup.mem_inf.mp h').1

end Erdos1162
