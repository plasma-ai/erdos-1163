module

public import Erdos1162.AlgebraicNormalForm
public import Erdos1162.LeadingMonomials
public import Mathlib.Order.Antichain

/-! Large antichains in the Boolean lattice on four coordinates. -/

set_option autoImplicit false

@[expose] public section

namespace Erdos1162.BinaryFourQuadraticAntichain

/-- The six masks supported on two coordinates. -/
def quadraticMasks : Finset (Fin 16) := Finset.univ.filter (fun a => (AlgebraicNormalForm.digitSet a).card = 2)

theorem quadraticMasks_card : quadraticMasks.card = 6 := by decide +kernel

private def omitCoordinate (a i : ℕ) : ℕ :=
  a % 2^i + (a / 2^(i+1))*2^i

/-- Delete the unique occupied coordinate of a singleton mask. For a triple,
first complement both masks. The remaining masks lie in the three chains
`0 ⊆ 1 ⊆ 3 ⊆ 7`, `2 ⊆ 6`, and `4 ⊆ 5` of the three-coordinate lattice. -/
private def incomparableChain (a b : Fin 16) : Fin 3 :=
  let triple := (AlgebraicNormalForm.digitSet a).card = 3
  let u := if triple then 15-a.val else a.val
  let v := if triple then 15-b.val else b.val
  let i := if u = 1 then 0 else if u = 2 then 1 else if u = 4 then 2 else 3
  match omitCoordinate v i with
  | 2 | 6 => 1
  | 4 | 5 => 2
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem incomparableChain_spec : ∀ a b c : Fin 16,
    (AlgebraicNormalForm.digitSet a).card ≠ 2 → ¬AlgebraicNormalForm.digitSet a ⊆ AlgebraicNormalForm.digitSet b → ¬AlgebraicNormalForm.digitSet b ⊆ AlgebraicNormalForm.digitSet a →
    ¬AlgebraicNormalForm.digitSet a ⊆ AlgebraicNormalForm.digitSet c → ¬AlgebraicNormalForm.digitSet c ⊆ AlgebraicNormalForm.digitSet a →
    incomparableChain a b = incomparableChain a c →
    AlgebraicNormalForm.digitSet b ⊆ AlgebraicNormalForm.digitSet c ∨ AlgebraicNormalForm.digitSet c ⊆ AlgebraicNormalForm.digitSet b := by
  decide +kernel

/-- The other masks of an antichain with a nonquadratic mask fit in three chains. -/
theorem card_le_four_of_nonquadratic_mem (s : Finset (Fin 16))
    (hs : IsAntichain (fun a b => AlgebraicNormalForm.digitSet a ⊆ AlgebraicNormalForm.digitSet b) (s : Set (Fin 16)))
    (a : Fin 16) (ha : a ∈ s) (hA : (AlgebraicNormalForm.digitSet a).card ≠ 2) : s.card ≤ 4 := by
  have hinj : Set.InjOn (incomparableChain a) ((s.erase a : Finset (Fin 16)) : Set (Fin 16)) := by
    intro b hb c hc he
    by_contra hne
    obtain ⟨hba,hbs⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hb)
    obtain ⟨hca,hcs⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hc)
    rcases incomparableChain_spec a b c hA
        (hs ha hbs hba.symm) (hs hbs ha hba)
        (hs ha hcs hca.symm) (hs hcs ha hca) he with hbc | hcb
    · exact hs hbs hcs hne hbc
    · exact hs hcs hbs (Ne.symm hne) hcb
  have hcard := Finset.card_le_card_of_injOn (incomparableChain a)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_erase_of_mem ha] at hcard
  omega

/-- An antichain with at least five masks consists of quadratic masks and
omits at most one of the six possible quadratic supports. -/
theorem quadraticMasks_of_five_le_card (s : Finset (Fin 16))
    (hs : IsAntichain (fun a b => AlgebraicNormalForm.digitSet a ⊆ AlgebraicNormalForm.digitSet b) (s : Set (Fin 16)))
    (hcard : 5 ≤ s.card) : s ⊆ quadraticMasks ∧ (quadraticMasks \ s).card ≤ 1 := by
  have hquad : s ⊆ quadraticMasks := by
    intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hA
    have h := card_le_four_of_nonquadratic_mem s hs a ha hA
    omega
  exact ⟨hquad,by rw [Finset.card_sdiff_of_subset hquad,quadraticMasks_card]; omega⟩

/-- info: 'Erdos1162.BinaryFourQuadraticAntichain.quadraticMasks_of_five_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadraticMasks_of_five_le_card

end Erdos1162.BinaryFourQuadraticAntichain
