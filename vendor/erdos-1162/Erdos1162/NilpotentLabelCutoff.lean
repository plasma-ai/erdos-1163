module

public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.NilpotentLabelRecovery

/-!
# Orbit cutoff for compressed nilpotent factors

For a factor label chart of `K ≤ S_b` with compressed images `B` and `O`, `binary_orbit_card_le` and
`odd_orbit_card_le` show that a point bearing an active label witnesses an original orbit at least
as large as the compressed one. `cutoff_factors` deduces that both compressed images inherit the
strict orbit cutoff `HasOrbitCutoff T` when every active coordinate appears among the original
labels.
-/

public section

open Equiv MulAction

namespace Erdos1162

private theorem orbit_card_le_of_coordinate_lifts {G H X Y Z : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H Y] [Finite X] (x : X) (y : Y)
    (label : X → Z) (embed : Y ↪ Z)
    (lift : ∀ h : H, ∃ g : G, label (g • x) = embed (h • y)) :
    Nat.card (orbit H y) ≤ Nat.card (orbit G x) := by
  classical
  have hl (z : orbit H y) : ∃ w : orbit G x, label w.val = embed z.val := by
    obtain ⟨h,hh⟩ := z.property
    obtain ⟨g,hg⟩ := lift h
    exact ⟨⟨g • x,mem_orbit x g⟩,hg.trans (congrArg embed hh)⟩
  choose f hf using hl
  refine Nat.card_le_card_of_injective f fun z w h => Subtype.ext (embed.injective ?_)
  rw [← hf z,← hf w,h]

namespace FactorLabelChart

variable {b a d : ℕ} {K : Subgroup (Perm (Fin b))} {B : Subgroup (Perm (Fin a))}
    {O : Subgroup (Perm (Fin d))} {h : a+d ≤ b}

/-- A point bearing the active binary label witnesses an original orbit at least as large. -/
theorem binary_orbit_card_le (C : FactorLabelChart K B O h) {x : Fin b} {i : Fin a}
    (hx : (C.labels x).2.1 = factorLabelEmbedding (by omega : a ≤ b) i) :
    Nat.card (orbit B i) ≤ Nat.card (orbit K x) := by
  refine orbit_card_le_of_coordinate_lifts x i (fun x => (C.labels x).2.1)
    (factorLabelEmbedding (by omega : a ≤ b)) ?_
  intro p
  obtain ⟨g,hg⟩ := C.pair_surjective (p,1)
  refine ⟨g,?_⟩
  have he := congrArg (fun z : Fin (b+1) × Fin (b+1) × Fin (b+1) => z.2.1)
    (C.equivariant g x)
  change (C.labels (g.val x)).2.1 = _ at he
  change (C.labels (g.val x)).2.1 =
    factorLabelEmbedding (by omega : a ≤ b) (p.val i)
  simpa only [moveFactorLabel,hg,hx,Perm.viaEmbedding_apply] using he

/-- A point bearing the active odd label witnesses an original orbit at least as large. -/
theorem odd_orbit_card_le (C : FactorLabelChart K B O h) {x : Fin b} {i : Fin d}
    (hx : (C.labels x).2.2 = factorLabelEmbedding (by omega : d ≤ b) i) :
    Nat.card (orbit O i) ≤ Nat.card (orbit K x) := by
  refine orbit_card_le_of_coordinate_lifts x i (fun x => (C.labels x).2.2)
    (factorLabelEmbedding (by omega : d ≤ b)) ?_
  intro o
  obtain ⟨g,hg⟩ := C.pair_surjective (1,o)
  refine ⟨g,?_⟩
  have he := congrArg (fun z : Fin (b+1) × Fin (b+1) × Fin (b+1) => z.2.2)
    (C.equivariant g x)
  change (C.labels (g.val x)).2.2 = _ at he
  change (C.labels (g.val x)).2.2 =
    factorLabelEmbedding (by omega : d ≤ b) (o.val i)
  simpa only [moveFactorLabel,hg,hx,Perm.viaEmbedding_apply] using he

/-- Both compressed permutation images inherit the original strict cutoff
when every active coordinate appears among the original labels. -/
theorem cutoff_factors {T : ℕ} (C : FactorLabelChart K B O h) (hK : HasOrbitCutoff T K)
    (hB : ∀ i : Fin a, ∃ x, (C.labels x).2.1 = factorLabelEmbedding (by omega : a ≤ b) i)
    (hO : ∀ i : Fin d, ∃ x, (C.labels x).2.2 = factorLabelEmbedding (by omega : d ≤ b) i) :
    HasOrbitCutoff T B ∧ HasOrbitCutoff T O := by
  constructor
  · intro i
    obtain ⟨x,hx⟩ := hB i
    exact (C.binary_orbit_card_le hx).trans_lt (hK x)
  · intro i
    obtain ⟨x,hx⟩ := hO i
    exact (C.odd_orbit_card_le hx).trans_lt (hK x)

end FactorLabelChart

/-- info: 'Erdos1162.FactorLabelChart.cutoff_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FactorLabelChart.cutoff_factors

end Erdos1162
