module

public import Erdos1162.BinaryExtraspecialModuleAugmentation
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

/-!
# Wide layers over the extraspecial K14 kernel

Checks the catalogue of fifteen stable extraspecial modules and their augmentations, each module
having augmentation codimension at most two. `k14_layers_of_wide` shows that if a stable pair of
layers `S`, `L` has width four over K14, with augmentation and K14 products inside the displacement
layer `D`, then `S` is the sum space `moduleBasis 5` and `L` is the parity space `moduleBasis 13`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

private theorem codedSpan_length (L : List (BitVec 8)) : (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => decide
  | cons a L ih => simp [codedSpan, ih, pow_succ, Nat.mul_two]

private theorem rank_submoduleOfCodes (L : List (BitVec 8)) (hnd : (codedSpan L).Nodup) :
    Module.finrank (ZMod 2) (submoduleOfCodes L) = L.length := by
  have h := card_of_codedSpan (submoduleOfCodes L) L hnd (mem_submoduleOfCodes L)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, codedSpan_length] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem catalogue_check : ∀ i : Fin 15,
    (codedSpan (moduleBasis i)).Nodup ∧ (codedSpan (augmentationBasis i)).Nodup ∧
      (moduleBasis i).length ≤ (augmentationBasis i).length + 2 := by decide +kernel

private theorem catalogue_eq (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (i : Fin 15)
    (hi : ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    M = submoduleOfCodes (moduleBasis i) := by
  ext v
  obtain ⟨a, rfl⟩ := vector_surjective v
  rw [hi, moduleMask, inMask_span, mem_submoduleOfCodes]

private theorem vector_and (a b : BitVec 8) : vector (a &&& b) = vector a * vector b := by
  funext j
  change (if (a &&& b).getLsbD j.val then (1 : ZMod 2) else 0) =
    (if a.getLsbD j.val then 1 else 0) * (if b.getLsbD j.val then 1 else 0)
  rw [BitVec.getLsbD_and]
  cases a.getLsbD j.val <;> cases b.getLsbD j.val <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem wide_pair_check : ∀ (i j : Fin 15),
    (moduleBasis i).length = (augmentationBasis i).length + 2 →
    (moduleBasis j).length = (augmentationBasis j).length + 2 →
    ((moduleBasis 5).all fun a => (moduleBasis i).all fun b =>
      inMask (augmentationMask j) (a &&& b)) = true → i = 5 ∧ j = 13 := by
  decide +kernel

/-- In the native extraspecial labels, width four in the two layers over
K14 forces the sum space at index five and the parity space at index thirteen.
The displacement layer may contain more than augmentation and products. -/
theorem k14_layers_of_wide
    (S L D : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hD : binaryAugmentation finBlock L ≤ D)
    (hproducts : ∀ a ∈ submoduleOfCodes (moduleBasis 5), ∀ b ∈ S, a*b ∈ D)
    (hwide : 4 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) +
      Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L) :
    S = submoduleOfCodes (moduleBasis 5) ∧ L = submoduleOfCodes (moduleBasis 13) := by
  obtain ⟨i, hi⟩ := exists_moduleMask S hS
  obtain ⟨j, hj⟩ := exists_moduleMask L hL
  have hSi := catalogue_eq S i hi
  have hLj := catalogue_eq L j hj
  have hAS := augmentation_eq_submoduleOfCodes S i hi
  have hAL := augmentation_eq_submoduleOfCodes L j hj
  obtain ⟨hSiNo, hAiNo, hSiBound⟩ := catalogue_check i
  obtain ⟨hLjNo, hAjNo, hLjBound⟩ := catalogue_check j
  have hdimD := Submodule.finrank_mono hD
  rw [hAS, hSi, hLj, rank_submoduleOfCodes _ hSiNo, rank_submoduleOfCodes _ hLjNo,
    rank_submoduleOfCodes _ hAiNo] at hwide
  rw [hAL, rank_submoduleOfCodes _ hAjNo] at hdimD
  have hSwide : (moduleBasis i).length = (augmentationBasis i).length + 2 := by omega
  have hLwide : (moduleBasis j).length = (augmentationBasis j).length + 2 := by omega
  have hDA : binaryAugmentation finBlock L = D := by
    apply Submodule.eq_of_le_of_finrank_le hD
    rw [hAL, rank_submoduleOfCodes _ hAjNo]
    omega
  have hmask : ((moduleBasis 5).all fun a => (moduleBasis i).all fun b =>
      inMask (augmentationMask j) (a &&& b)) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    have hak : vector a ∈ submoduleOfCodes (moduleBasis 5) :=
      (mem_submoduleOfCodes _ _).mpr (basis_mem_codedSpan ha)
    have hbs : vector b ∈ S := hSi.symm ▸ (mem_submoduleOfCodes _ _).mpr (basis_mem_codedSpan hb)
    have hab := hproducts (vector a) hak (vector b) hbs
    rw [← vector_and, ← hDA, hAL, mem_submoduleOfCodes, ← inMask_span] at hab
    exact hab
  obtain ⟨rfl, rfl⟩ := wide_pair_check i j hSwide hLwide hmask
  exact ⟨hSi, hLj⟩

end Erdos1162.ExtraspecialBinaryModule
