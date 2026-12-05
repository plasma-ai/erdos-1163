module

public import Erdos1162.BinaryExtraspecialK14Orbit

/-!
# Three-orbit witnesses for the K14 physical state

`physicalLayers_injective` shows that a binary function on the original points is determined by its
value at the point labelled zero in each pair and by its pair sums. Assume the extraspecial
eight-block frame has zero-offset lifts of the whole top and the K14 kernel space. If
`physicalLayers` maps `M` onto `state` and the binary augmentation of `M` has order at most 64,
`three_orbit_witnesses_of_state` gives every vector outside `M` three group translates pairwise
distinct modulo the augmentation of `M`.
-/

public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialK14

open Equiv BinaryPermutationGeneration ExtraspecialBinaryModule
open ExtraspecialBlock (finBlock)

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- Zero values and pair sums determine the function on the original points. -/
theorem physicalLayers_injective : Function.Injective (physicalLayers F) := by
  intro f g h
  funext x
  obtain ⟨⟨i,a⟩,rfl⟩ := F.coordinateEquiv.surjective x
  have h0 : f (F.coordinateEquiv (i,0)) = g (F.coordinateEquiv (i,0)) := congrFun (congrArg Prod.fst h) i
  have hsum : f (F.coordinateEquiv (i,0)) + f (F.coordinateEquiv (i,1)) =
      g (F.coordinateEquiv (i,0)) + g (F.coordinateEquiv (i,1)) := congrFun (congrArg Prod.snd h) i
  rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide +kernel) a with rfl | rfl
  · exact h0
  · rw [h0] at hsum
    exact add_left_cancel hsum

/-- The original action has three translates of every outside function
separated modulo the actual augmentation of the physical model state. -/
theorem three_orbit_witnesses_of_state [Finite X]
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : M.map (physicalLayers F) = state)
    (hcard : Nat.card (binaryAugmentation U M) ≤ 64) :
    ∀ v : X → ZMod 2, v ∉ M → ∃ u : Fin 3 → U, ∀ i j, i ≠ j →
      shift (u i) v + shift (u j) v ∉ binaryAugmentation U M := by
  have hAug := map_augmentation_eq_radical_of_card_le F hzero htop hK M hM.ge hcard
  obtain ⟨u,hu⟩ := exists_actual_separated_three_rows_outside_state F hzero htop hK
  intro v hv
  have hv' : physicalLayers F v ∉ state := by
    rw [← hM]
    intro he
    obtain ⟨w,hw,hwv⟩ := Submodule.mem_map.mp he
    exact hv (physicalLayers_injective F hwv ▸ hw)
  refine ⟨u,fun i j hij h => ?_⟩
  have hmap : physicalLayers F (shift (u i) v + shift (u j) v) ∈ radical := by
    rw [← hAug]
    exact Submodule.mem_map.mpr ⟨_,h,rfl⟩
  have he : shift (u i) v + shift (u j) v = shift (u i) v - shift (u j) v :=
    funext fun x => (show ∀ a b : ZMod 2, a+b=a-b by decide +kernel) _ _
  rw [he,map_sub] at hmap
  exact hu v hv' i j hij hmap

/-- info: 'Erdos1162.ExtraspecialK14.three_orbit_witnesses_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_orbit_witnesses_of_state

end Erdos1162.ExtraspecialK14
