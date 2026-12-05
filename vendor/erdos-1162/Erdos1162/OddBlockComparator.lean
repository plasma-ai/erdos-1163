module

public import Erdos1162.OddShortComparator
public import Erdos1162.NonaffineBlockDeletion

/-!
# Two-label comparators from semisimple covers

`HasTwoLabelComparator U` compares quotient maps from every `J ≤ S_b` to `U ≤ S_w` with those to a
fixed `C ≤ S_v`, at cost `D·(b+1)^d` with `v+2 ≤ w`. `hasTwoLabelComparator_of_semisimple` gives the
comparison when `C` surjects onto `U/M` for a normal subgroup `M` with a direct power decomposition.
`hasTwoLabelComparator_of_original_block` treats a transitive action on at least two blocks of size
at least two whose block component has a transitive normal subgroup with a direct power
decomposition.
-/

public section

open Equiv MulAction

namespace Erdos1162

open scoped Pointwise

/-- A literal action has a comparator of polynomial cost saving at least two labels. -/
@[expose] def HasTwoLabelComparator {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ v, v+2 ≤ w ∧ ∃ (C : Subgroup (Perm (Fin v))) (D d : ℕ),
    ∀ b (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D * (b+1)^d * Nat.card (OrbitQuotientMap J C)

/-- A two-label quotient cover with a semisimple kernel has a polynomial odd row
for every exterior action. -/
theorem hasTwoLabelComparator_of_semisimple {w v : ℕ} (hv : v+2 ≤ w)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (D : DirectPowerDecomposition M) (C : Subgroup (Perm (Fin v)))
    (f : C →* U ⧸ M) (hf : Function.Surjective f) :
    HasTwoLabelComparator U := by
  refine ⟨v,hv,C,semisimpleCoverWeight (U ⧸ M) D 0,2*D.n,?_⟩
  intro b J
  simpa only [semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one] using
    orbitQuotientMap_le_semisimple_cover J M D C f hf

/-- Every original block cover with a transitive semisimple component supplies
the two-label comparison, including when the compression kernel is trivial. -/
theorem hasTwoLabelComparator_of_original_block {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal] [IsPretransitive S (b ⁻¹' {x₀})]
    (D : DirectPowerDecomposition S) :
    HasTwoLabelComparator U := by
  obtain ⟨E,hE,⟨n,⟨e⟩⟩,C,f,hf⟩ := original_block_quotient_cover U b hb x₀ hr hs S D
  cases n with
  | zero =>
    have hbot : E = ⊥ := by
      apply le_antisymm _ bot_le
      intro g hg
      have h : (⟨g,hg⟩ : E) = 1 := e.injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val h
    subst E
    refine ⟨v,le_rfl,C,1,0,?_⟩
    intro b J
    simpa using orbitQuotientMap_card_le_of_surjective J
      (QuotientGroup.quotientBot.toMonoidHom.comp f) (QuotientGroup.quotientBot.surjective.comp hf)
  | succ n =>
    apply hasTwoLabelComparator_of_semisimple le_rfl U E _ C f hf
    exact {
      T := D.T, n := n+1, n_pos := Nat.succ_pos _, equiv := e }

end Erdos1162

/-- info: 'Erdos1162.hasTwoLabelComparator_of_original_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.hasTwoLabelComparator_of_original_block
