module

public import Erdos1162.BinaryMaximalLeadingWidth
public import Mathlib.Order.Preorder.Finite

/-!
# Generator bounds from maximal labels of a lowering relation

Defines maximal labels for a reflexive, transitive relation on sixteen labels whose nonidentity
moves strictly decrease a weight. In injective linear coordinates, suppose the translate span of
each vector in a stable binary function space realizes every permitted move from its leading label.
One seed per maximal attainable label then suffices (`generated_of_maximal_leading_relation`), and
the same count bounds ambient normal generators for a normal subgroup contained in the pair kernel
when applied to its flip space (`normalGen_le_card_maximal_leading_relation`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162.BinaryPermutationGeneration

open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)

/-- A maximal label cannot be reached from any other available label. -/
def maximalRelLabels (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel]
    (s : Finset (Fin 16)) : Finset (Fin 16) :=
  s.filter fun a => ∀ b ∈ s, rel b a → b = a

theorem maximalRelLabels_antichain (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel]
    (s : Finset (Fin 16)) : IsAntichain rel (maximalRelLabels rel s : Set (Fin 16)) := by
  intro a ha b hb hne hab
  exact hne ((Finset.mem_filter.mp hb).2 a (Finset.mem_filter.mp ha).1 hab)

/-- Every available label can be reached from a maximal available label
when nonidentity moves strictly lower a well-founded weight. -/
theorem exists_maximalRelLabel (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel]
    (weight : Fin 16 → ℕ)
    (hrefl : ∀ a, rel a a)
    (htrans : ∀ ⦃a b c⦄, rel a b → rel b c → rel a c)
    (hstrict : ∀ a b, rel a b → b ≠ a → weight b < weight a)
    (s : Finset (Fin 16)) {a : Fin 16} (ha : a ∈ s) :
    ∃ b ∈ maximalRelLabels rel s, rel b a := by
  let t := s.filter fun b => rel b a
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hrefl a⟩⟩
  obtain ⟨b, hb⟩ := t.exists_maximalFor weight ht
  obtain ⟨hbs, hba⟩ := Finset.mem_filter.mp hb.1
  refine ⟨b, Finset.mem_filter.mpr ⟨hbs, ?_⟩, hba⟩
  intro c hc hcb
  by_contra hne
  have hct : c ∈ t := Finset.mem_filter.mpr ⟨hc, htrans hcb hba⟩
  have hlt := hstrict c b hcb (Ne.symm hne)
  exact (not_lt_of_ge (hb.2 hct hlt.le)) hlt

/-- A generating tuple can be chosen with one vector for each maximal
attainable label of the actual translate relation. -/
theorem generated_of_maximal_leading_relation {G I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel] (weight : Fin 16 → ℕ)
    (hrefl : ∀ a, rel a a)
    (htrans : ∀ ⦃a b c⦄, rel a b → rel b c → rel a c)
    (hstrict : ∀ a b, rel a b → b ≠ a → weight b < weight a)
    (hstep : ∀ v ∈ M, ∀ a b : Fin 16, rel a b → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b) :
    Generated G M (maximalRelLabels rel (attainableLabels C M)).card := by
  classical
  let s := attainableLabels C M
  let maxima := maximalRelLabels rel s
  let e : Fin maxima.card ≃ ↥maxima := maxima.equivFin.symm
  have hseed (j : Fin maxima.card) : ∃ v : M, IsLeadingCoordinate C v.val (e j).val :=
    (mem_attainableLabels C M (e j).val).mp (Finset.mem_filter.mp (e j).property).1
  let seed (j : Fin maxima.card) := (hseed j).choose
  apply generated_of_leading_seeds G M hM C hC seed
  intro v hv a ha
  have has : a ∈ s := (mem_attainableLabels C M a).mpr ⟨⟨v, hv⟩, ha⟩
  obtain ⟨b, hb, hba⟩ := exists_maximalRelLabel rel weight hrefl htrans hstrict s has
  obtain ⟨j, hj⟩ := e.surjective ⟨b, hb⟩
  have hjlead : IsLeadingCoordinate C (seed j).val (e j).val := (hseed j).choose_spec
  rw [hj] at hjlead
  exact ⟨j, hstep (seed j).val (seed j).property b a hba hjlead⟩

end Erdos1162.BinaryPermutationGeneration

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels)

/-- Actual lowering operators bound the number of ambient normal generators
of any given normal subgroup inside the pair kernel. -/
theorem normalGen_le_card_maximal_leading_relation {X I : Type} [Fact (Nat.Prime 2)]
    {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)
    (K : Subgroup U) [K.Normal] (hK : K ≤ F.blockKernel)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel] (weight : Fin 16 → ℕ)
    (hrefl : ∀ a, rel a a)
    (htrans : ∀ ⦃a b c⦄, rel a b → rel b c → rel a c)
    (hstrict : ∀ a b, rel a b → b ≠ a → weight b < weight a)
    (hstep : let : MulAction U I := MulAction.compHom I F.blockPerm
      ∀ v ∈ F.normalSpace K hK, ∀ a b : Fin 16, rel a b → IsLeadingCoordinate C v a →
        ∃ w ∈ translateSpan U v, IsLeadingCoordinate C w b) :
    normalGenerationNumber K ≤ (maximalRelLabels rel (attainableLabels C (F.normalSpace K hK))).card := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  apply F.normalGen_le_of_binary_generated K hK
  exact generated_of_maximal_leading_relation _ (F.binary_normalSpace_stable K hK)
    C hC rel weight hrefl htrans hstrict hstep

end Erdos1162.CyclicBlockCoordinates
