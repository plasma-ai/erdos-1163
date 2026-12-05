module

public import Erdos1162.InnerOrderThirtyTwoAxisData
public import Erdos1162.BinaryPermutationGeneration
public import Erdos1162.SectionCoverage

/-!
# Stable subspaces for the nonextraspecial order-32 top

Defines `axisMask i`, the span masks of the nineteen axis bases. For the subgroup `H` of the
binary-tree group whose census row is `canonicalMask`, checked orbit and join rows show that every
subspace of `(ZMod 2)^8` stable under the permutation image of `H` is one of the nineteen axes
(`exists_axisMask`). `vector_actWord_eq_shift` relates the action of tree words on bit vectors to
`shift`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.InnerOrderThirtyTwo

open TreeSylowEight ExtraspecialBinaryModule BinaryPermutationGeneration

def axisMask (i : Fin 19) : BitVec 256 := spanMask (axisBasis i)

private def joinRow (i j : Fin 19) : Fin 19 × List (BitVec 8 × BitVec 8) :=
  joinBasis ⟨i.val * 19 + j.val, by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem orbitBasis_check (a : Fin 256) :
    let row := orbitBasis a
    (row.2.all fun w => canonicalMask.getLsbD w.val) = true ∧
      spanMask (row.2.map fun w => actWord w (BitVec.ofFin a)) = axisMask row.1 ∧
      inMask (axisMask row.1) (BitVec.ofFin a) = true := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem joinBasis_check (i j : Fin 19) :
    let row := joinRow i j
    (row.2.all fun (x,y) => inMask (axisMask i) x && inMask (axisMask j) y) = true ∧
      row.2.map (fun (x,y) => x ^^^ y) = axisBasis row.1 ∧
      axisMask i ||| axisMask row.1 = axisMask row.1 ∧
      axisMask j ||| axisMask row.1 = axisMask row.1 := by
  revert i j
  decide +kernel

theorem word_mem_of_bit {H : Subgroup Element} (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (w : Fin 128) (hw : canonicalMask.getLsbD w.val = true) :
    (⟨w⟩ : Element) ∈ H := by
  apply (IndexTwoCensus.mem_members).mp
  rw [hm]
  exact mem_maskRow.mpr hw

theorem vector_actWord_eq_shift {H : Subgroup Element}
    (g : H.map elementPermutation) (w : Fin 128)
    (hg : g.val = elementPermutation ⟨w⟩) (a : BitVec 8) :
    vector (actWord w a) = shift g⁻¹ (vector a) := by
  funext i
  rw [vector_actWord,shift_apply,inv_inv]
  change vector a (action (word w) i) = vector a (g.val i)
  rw [hg,elementPermutation_apply,action_word_eq_bitAction]

private theorem orbit_row_mem {H : Subgroup Element}
    (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable (H.map elementPermutation) M) {a : BitVec 8} (ha : vector a ∈ M) :
    ∀ b : BitVec 8, inMask (axisMask (orbitBasis a.toFin).1) b = true → vector b ∈ M := by
  intro b hb
  obtain ⟨hw,hrow,_⟩ := orbitBasis_check a.toFin
  rw [BitVec.ofFin_toFin] at hrow
  rw [← hrow,inMask_span] at hb
  apply codedSpan_mem M _ ?_ b hb
  intro x hx
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hx
  let g : H.map elementPermutation := ⟨elementPermutation ⟨w⟩,
    ⟨_,word_mem_of_bit hm w (List.all_eq_true.mp hw w hw'),rfl⟩⟩
  rw [vector_actWord_eq_shift g w rfl a]
  exact hM g⁻¹ _ ha

private theorem join_row_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (i j : Fin 19) (hi : ∀ b : BitVec 8, inMask (axisMask i) b = true → vector b ∈ M)
    (hj : ∀ b : BitVec 8, inMask (axisMask j) b = true → vector b ∈ M) :
    ∀ b : BitVec 8, inMask (axisMask (joinRow i j).1) b = true → vector b ∈ M := by
  intro b hb
  obtain ⟨hw,hrow,_,_⟩ := joinBasis_check i j
  change inMask (spanMask _) b = true at hb
  rw [← hrow,inMask_span] at hb
  apply codedSpan_mem M _ ?_ b hb
  intro x hx
  obtain ⟨⟨a,c⟩,hac,rfl⟩ := List.mem_map.mp hx
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw (a,c) hac)
  rw [vector_xor]
  exact M.add_mem (hi _ h.1) (hj _ h.2)

private def rowFinset (i : Fin 19) : Finset (BitVec 8) := (codedSpan (axisBasis i)).toFinset

private theorem mem_rowFinset (i : Fin 19) (a : BitVec 8) :
    a ∈ rowFinset i ↔ inMask (axisMask i) a = true := by
  rw [rowFinset,List.mem_toFinset,axisMask,inMask_span]

/-- Every stable subspace for the canonical top occurs in the checked axis catalog. -/
theorem exists_axisMask {H : Subgroup Element} (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable (H.map elementPermutation) M) :
    ∃ i : Fin 19, ∀ a : BitVec 8, vector a ∈ M ↔ inMask (axisMask i) a = true := by
  classical
  let compatible := Finset.univ.filter fun i : Fin 19 =>
    ∀ a : BitVec 8, inMask (axisMask i) a = true → vector a ∈ M
  have hzero : (orbitBasis (0 : BitVec 8).toFin).1 ∈ compatible := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,orbit_row_mem hm M hM (by rw [vector_zero]; exact M.zero_mem)⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image compatible (fun j => (rowFinset j).card) ⟨_,hzero⟩
  have hi' := (Finset.mem_filter.mp hi).2
  refine ⟨i,fun a => ⟨fun ha => ?_,hi' a⟩⟩
  by_contra hnot
  let j := (orbitBasis a.toFin).1
  let k := (joinRow i j).1
  have hj : ∀ a' : BitVec 8, inMask (axisMask j) a' = true → vector a' ∈ M :=
    orbit_row_mem hm M hM ha
  have hk : k ∈ compatible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,join_row_mem M i j hi' hj⟩
  obtain ⟨_,_,hik,hjk⟩ := joinBasis_check i j
  have hsubset : rowFinset i ⊆ rowFinset k := fun v hv =>
    (mem_rowFinset _ _).mpr (mask_transfer hik ((mem_rowFinset _ _).mp hv))
  have haj : inMask (axisMask j) a = true := by
    simpa using (orbitBasis_check a.toFin).2.2
  have hak := (mem_rowFinset k a).mpr (mask_transfer hjk haj)
  exact (Nat.not_lt_of_ge (hmax k hk))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset,fun he =>
      hnot ((mem_rowFinset _ _).mp (he.symm ▸ hak))⟩))

end Erdos1162.InnerOrderThirtyTwo
