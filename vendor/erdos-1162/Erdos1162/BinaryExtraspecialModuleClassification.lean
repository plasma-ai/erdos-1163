module

public import Erdos1162.BinaryExtraspecialModuleSpans
public import Erdos1162.BinaryExtraspecialModuleData
public import Erdos1162.BinaryPermutationGeneration

/-!
# Classification of stable modules for the extraspecial top

Defines `moduleMask i`, the 256-bit mask of the span of `moduleBasis i`, and checks orbit and join
witnesses showing that the catalogue is closed under taking the span of an orbit and under joins.
`exists_moduleMask` concludes that every stable subspace of the binary permutation module of
`ExtraspecialBlock.finBlock` on eight points is one of the fifteen catalogue modules.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock
open BinaryPermutationGeneration

def moduleMask (i : Fin 15) : BitVec 256 := spanMask (moduleBasis i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem orbitBasis_check (a : Fin 256) :
    let row := orbitBasis a
    (row.2.all fun w => blockWordMask.testBit w.val) = true ∧
      spanMask (row.2.map fun w => actWord w (BitVec.ofFin a)) = moduleMask row.1 ∧
      inMask (moduleMask row.1) (BitVec.ofFin a) = true := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem joinBasis_check (i j : Fin 15) :
    let row := joinBasis i j
    (row.2.all fun (x,y) => inMask (moduleMask i) x && inMask (moduleMask j) y) = true ∧
      row.2.map (fun (x,y) => x ^^^ y) = moduleBasis row.1 ∧
      moduleMask i ||| moduleMask row.1 = moduleMask row.1 ∧
      moduleMask j ||| moduleMask row.1 = moduleMask row.1 := by
  revert i j
  decide +kernel

theorem vector_actWord_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) {a : BitVec 8} (ha : vector a ∈ M)
    {w : Fin 128} (hw : w ∈ actionWords) : vector (actWord w a) ∈ M := by
  let g : finBlock := ⟨TreeSylowEight.action (TreeSylowEight.word w),(mem_actionWords _).mp hw⟩
  have he : vector (actWord w a) = shift g⁻¹ (vector a) := by
    funext i
    rw [vector_actWord,shift_apply,inv_inv]
    rfl
  rw [he]
  exact hM g⁻¹ (vector a) ha

private theorem orbit_basis_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) {a : BitVec 8} (ha : vector a ∈ M) :
    ∀ b : BitVec 8, inMask (moduleMask (orbitBasis a.toFin).1) b = true → vector b ∈ M := by
  intro b hb
  obtain ⟨hw,hrow,_⟩ := orbitBasis_check a.toFin
  rw [BitVec.ofFin_toFin] at hrow
  rw [← hrow,inMask_span] at hb
  apply codedSpan_mem M _ ?_ b hb
  intro x hx
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hx
  exact vector_actWord_mem M hM ha
    (List.mem_filter.mpr ⟨List.mem_finRange _,List.all_eq_true.mp hw w hw'⟩)

private theorem join_basis_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (i j : Fin 15) (hi : ∀ b : BitVec 8, inMask (moduleMask i) b = true → vector b ∈ M)
    (hj : ∀ b : BitVec 8, inMask (moduleMask j) b = true → vector b ∈ M) :
    ∀ b : BitVec 8, inMask (moduleMask (joinBasis i j).1) b = true → vector b ∈ M := by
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

private def rowFinset (i : Fin 15) : Finset (BitVec 8) := (codedSpan (moduleBasis i)).toFinset

private theorem mem_rowFinset (i : Fin 15) (a : BitVec 8) :
    a ∈ rowFinset i ↔ inMask (moduleMask i) a = true := by
  rw [rowFinset,List.mem_toFinset,moduleMask,inMask_span]

/-- Every stable subspace of the actual extraspecial permutation module occurs in the catalog. -/
theorem exists_moduleMask (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) :
    ∃ i : Fin 15, ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true := by
  classical
  let compatible := Finset.univ.filter fun i : Fin 15 =>
    ∀ a : BitVec 8, inMask (moduleMask i) a = true → vector a ∈ M
  have hzero : (orbitBasis (0 : BitVec 8).toFin).1 ∈ compatible := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,orbit_basis_mem M hM (by rw [vector_zero]; exact M.zero_mem)⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image compatible (fun j => (rowFinset j).card) ⟨_,hzero⟩
  have hi' := (Finset.mem_filter.mp hi).2
  refine ⟨i,fun a => ⟨fun ha => ?_,hi' a⟩⟩
  by_contra hnot
  let j := (orbitBasis a.toFin).1
  let k := (joinBasis i j).1
  have hj : ∀ a' : BitVec 8, inMask (moduleMask j) a' = true → vector a' ∈ M :=
    orbit_basis_mem M hM ha
  have hk : k ∈ compatible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,join_basis_mem M i j hi' hj⟩
  obtain ⟨_,_,hik,hjk⟩ := joinBasis_check i j
  have hsubset : rowFinset i ⊆ rowFinset k := fun v hv =>
    (mem_rowFinset _ _).mpr (mask_transfer hik ((mem_rowFinset _ _).mp hv))
  have haj : inMask (moduleMask j) a = true := by
    simpa using (orbitBasis_check a.toFin).2.2
  have hak := (mem_rowFinset k a).mpr (mask_transfer hjk haj)
  exact (Nat.not_lt_of_ge (hmax k hk))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset,fun he =>
      hnot ((mem_rowFinset _ _).mp (he.symm ▸ hak))⟩))

end Erdos1162.ExtraspecialBinaryModule
