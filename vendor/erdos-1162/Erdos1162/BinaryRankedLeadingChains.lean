module

public import Erdos1162.BinaryLeadingWidth
import Mathlib.Data.Finset.Max

/-!
# Generation from ranked leading chains

Assign the coordinates of an injective linear coordinate map to `k` chains and rank them
independently of their coordinate order. Suppose that for each vector in a stable binary function
subspace, its translate span realizes every leading coordinate of equal or higher rank in the chain
of its leading coordinate. Then the subspace is spanned by translates of at most `k` vectors
(`generated_of_ranked_leading_chains`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.BinaryPermutationGeneration


variable (G : Type*) {I : Type*} [Group G] [MulAction G I]

/-- Choose one seed per chain according to an order independent of the
order on leading coordinates. -/
theorem generated_of_ranked_leading_chains {d k : ℕ}
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (hC : Function.Injective C)
    (chain : Fin d → Fin k) (rank : Fin d → ℕ)
    (hraise : ∀ (v : I → ZMod 2), v ∈ M → ∀ a b : Fin d,
      rank a ≤ rank b → chain a = chain b → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b) :
    Generated G M k := by
  classical
  let leads (j : Fin k) := Finset.univ.filter fun a => chain a = j ∧ ∃ v : M, IsLeadingCoordinate C v.val a
  have hchoose (j : Fin k) (hn : (leads j).Nonempty) :
      ∃ a ∈ leads j, ∀ b ∈ leads j, rank a ≤ rank b :=
    Finset.exists_min_image (leads j) rank hn
  have hseed (j : Fin k) (hn : (leads j).Nonempty) :
      ∃ v : M, IsLeadingCoordinate C v.val (hchoose j hn).choose :=
    (Finset.mem_filter.mp (hchoose j hn).choose_spec.1).2.2
  let seed (j : Fin k) : M := if hn : (leads j).Nonempty then (hseed j hn).choose else 0
  apply generated_of_leading_seeds G M hM C hC seed
  intro v hv b hb
  let j := chain b
  have hbmem : b ∈ leads j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ⟨⟨v, hv⟩, hb⟩⟩
  let hn : (leads j).Nonempty := ⟨b, hbmem⟩
  let a := (hchoose j hn).choose
  have ha : a ∈ leads j := (hchoose j hn).choose_spec.1
  have hrank : rank a ≤ rank b := (hchoose j hn).choose_spec.2 b hbmem
  have hchain : chain a = chain b := (Finset.mem_filter.mp ha).2.1
  have hlead : IsLeadingCoordinate C (seed j).val a := by
    dsimp only [seed, a]
    rw [dite_eq_left hn]
    exact (hseed j hn).choose_spec
  exact ⟨j, hraise (seed j).val (seed j).property a b hrank hchain hlead⟩

end Erdos1162.BinaryPermutationGeneration
