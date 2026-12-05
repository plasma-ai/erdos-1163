module

public import Erdos1162.BinaryExtraspecialModuleAugmentation

/-!
# Coordinatewise products of large extraspecial kernel rows

For `finBlock`-stable submodules `K` and `S` of `Fin 8 → ZMod 2`, each four times the size of its
binary augmentation, with `8 < |K|`, a submodule `P` containing every coordinatewise product `k * s`
spans the whole module together with the vector of the word `1`
(`sup_span_word_one_eq_top_of_large_head_two`). The proof reduces to three head masks and a checked
list of product pairs.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open BinaryPermutationGeneration ExtraspecialBlock

private def headMask (i : Fin 3) : BitVec 256 :=
  (headTwoMasks[i.val]'(by exact i.isLt)).1

/-- Each pair supplies one coordinatewise product. The extra vector is word one. -/
private def productPairs (i j : Fin 3) : List (BitVec 8 × BitVec 8) :=
  ![![[], [], []],
    ![[(3,15), (12,15), (48,51), (85,15), (85,51), (85,195), (149,195)],
      [(3,3), (12,12), (12,85), (48,48), (48,85), (85,85), (149,149)],
      [(3,3), (12,5), (12,9), (48,17), (48,33), (85,65), (149,129)]],
    ![[(3,15), (5,15), (9,15), (17,51), (33,51), (65,195), (129,195)],
      [(3,3), (5,12), (9,12), (17,48), (33,48), (65,85), (129,149)],
      [(3,3), (5,5), (9,9), (17,17), (33,33), (65,65), (129,129)]]] i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem productPairs_check : ∀ i j : Fin 3, i ≠ 0 →
    ((productPairs i j).all fun (k,s) => inMask (headMask i) k && inMask (headMask j) s) = true ∧
    spanMask (1 :: (productPairs i j).map (fun (k,s) => k &&& s)) = BitVec.allOnes 256 := by
  decide +kernel

theorem vector_and (k s : BitVec 8) : vector (k &&& s) = vector k * vector s := by
  funext i
  change (if (k &&& s).getLsbD i.val then 1 else 0 : ZMod 2) =
    (if k.getLsbD i.val then 1 else 0) * (if s.getLsbD i.val then 1 else 0)
  rw [BitVec.getLsbD_and]
  cases k.getLsbD i.val <;> cases s.getLsbD i.val <;> decide +kernel

private theorem eq_top_of_productPairs
    (K S P : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (i j : Fin 3) (hi : i ≠ 0)
    (hK : ∀ a : BitVec 8, vector a ∈ K ↔ inMask (headMask i) a = true)
    (hS : ∀ a : BitVec 8, vector a ∈ S ↔ inMask (headMask j) a = true)
    (hP : ∀ k ∈ K, ∀ s ∈ S, k*s ∈ P) :
    P ⊔ Submodule.span (ZMod 2) {vector (1 : BitVec 8)} = ⊤ := by
  let M := P ⊔ Submodule.span (ZMod 2) {vector (1 : BitVec 8)}
  apply top_unique
  intro v _
  obtain ⟨a,rfl⟩ := vector_surjective v
  obtain ⟨hp,hspan⟩ := productPairs_check i j hi
  have ha : inMask (spanMask (1 :: (productPairs i j).map (fun (k,s) => k &&& s))) a = true := by
    rw [hspan]
    change (BitVec.allOnes 256).getLsbD a.toNat = true
    rw [BitVec.getLsbD_allOnes,decide_eq_true_eq]
    exact a.isLt
  apply codedSpan_mem M _ ?_ a ((inMask_span _ _).mp ha)
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  · obtain ⟨⟨k,s⟩,hks,rfl⟩ := List.mem_map.mp hb
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp (k,s) hks)
    rw [vector_and]
    exact Submodule.mem_sup_left (hP _ ((hK k).mpr h.1) _ ((hS s).mpr h.2))

private theorem exists_headMask (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M)
    (hcard : Nat.card M = 4 * Nat.card (binaryAugmentation finBlock M)) :
    ∃ i : Fin 3, ∀ a : BitVec 8, vector a ∈ M ↔ inMask (headMask i) a = true := by
  obtain ⟨row,hrow,hm,_⟩ := exists_headTwoMasks M hM hcard
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hrow
  have hi' : i < 3 := hi
  refine ⟨⟨i,hi'⟩,fun a => ?_⟩
  change vector a ∈ M ↔ inMask (headTwoMasks[i]'hi).1 a = true
  rw [he]
  exact hm a

private theorem card_eq_eight_of_headMask_zero (K : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hK : ∀ a : BitVec 8, vector a ∈ K ↔ inMask (headMask 0) a = true) : Nat.card K = 8 := by
  have he : headMask 0 = spanMask [15,51,195] := by decide +kernel
  have hc : (codedSpan [15,51,195]).Nodup := by decide +kernel
  have hm (a : BitVec 8) : vector a ∈ K ↔ a ∈ codedSpan [15,51,195] := by
    rw [hK a,he,inMask_span]
  exact card_of_codedSpan K [15,51,195] hc hm

/-- In the large kernel rows, the coordinatewise products and one fixed vector
generate the entire binary permutation module. -/
theorem sup_span_word_one_eq_top_of_large_head_two
    (K S P : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hK : Stable finBlock K) (hS : Stable finBlock S)
    (hKhead : Nat.card K = 4 * Nat.card (binaryAugmentation finBlock K))
    (hShead : Nat.card S = 4 * Nat.card (binaryAugmentation finBlock S))
    (hlarge : 8 < Nat.card K)
    (hP : ∀ k ∈ K, ∀ s ∈ S, k*s ∈ P) :
    P ⊔ Submodule.span (ZMod 2) {vector (1 : BitVec 8)} = ⊤ := by
  obtain ⟨i,hi⟩ := exists_headMask K hK hKhead
  obtain ⟨j,hj⟩ := exists_headMask S hS hShead
  have hne : i ≠ 0 := by
    rintro rfl
    rw [card_eq_eight_of_headMask_zero K hi] at hlarge
    omega
  exact eq_top_of_productPairs K S P i j hne hi hj hP

/-- info: 'Erdos1162.ExtraspecialBinaryModule.sup_span_word_one_eq_top_of_large_head_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sup_span_word_one_eq_top_of_large_head_two

end Erdos1162.ExtraspecialBinaryModule
