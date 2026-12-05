module

public import Erdos1162.ElementaryEightOffsetNormalization
public import Erdos1162.ElementaryEightOffsetCarry

/-!
# Source orientation of regular eight-point top lifts

Choose lifts of three distinct nonzero directions in a regular eight-block chart. Assume the block
kernel's flip space consists of vectors with vanishing moments of degrees zero and one, and some
`D ⊴ U` contained in the block kernel has flip vectors whose moments through degree two vanish. If
`D` contains the squares and mixed commutators of the chosen lifts,
`exists_source_orientation_of_regular_eight_carries` gives one orientation vector that moves the
displacements of all three chosen lifts into the block kernel's flip space.
-/

public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightCarry

/-- In the original pair coordinates, one orientation vector moves every
chosen regular-top lift into the actual flip space. -/
theorem exists_source_orientation_of_regular_eight_carries {X : Type}
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3)
    (he : ∀ g x, e (g • x) = c g ^^^ e x)
    (u : Fin 3 → U) (hdir : ∀ i, c (F.blockPerm.rangeRestrict (u i)) ≠ 0)
    (hinj : Function.Injective (fun i => c (F.blockPerm.rangeRestrict (u i))))
    (hK : ∀ z : Vector,
      z ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap ↔ inJ2 z)
    (D : Subgroup U) [D.Normal] (hD : D ≤ F.blockKernel)
    (hD3 : ∀ z ∈ (F.normalSpace D hD).map (elementaryEightLabelMap e).toLinearMap, inJ3 z)
    (hsquare : ∀ i, (u i)^2 ∈ D) (hmixed : ∀ i j, i ≠ j → ⁅u i,u j⁆ ∈ D) :
    ∃ a : Fin 8 → ZMod 2, ∀ i,
      F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a ∈ F.normalSpace F.blockKernel le_rfl := by
  let L := elementaryEightLabelMap e
  let s : Fin 3 → BitVec 3 := fun i => c (F.blockPerm.rangeRestrict (u i))
  let v : Fin 3 → Vector := fun i => L (F.displacement (u i))
  have hs (i : Fin 3) : inJ3 (delta (s i) (v i)) := by
    let z := F.displacement ((u i)^2)
    have hz : z ∈ F.normalSpace D hD := ⟨⟨(u i)^2,hsquare i⟩,rfl⟩
    have hm := hD3 (L z) (Submodule.mem_map.mpr ⟨z,hz,rfl⟩)
    change inJ3 (elementaryEightLabelMap e
      (F.displacement (⟨(u i)^2,hD (hsquare i)⟩ : F.blockKernel))) at hm
    rw [F.bits_square_eq_delta e c he] at hm
    exact hm
  have hm (i j : Fin 3) (hij : i ≠ j) : inJ3 (delta (s j) (v i) + delta (s i) (v j)) :=
    hD3 _ (F.mixed_delta_mem_of_commutator_mem e c he D hD (u i) (u j) (hmixed i j hij))
  obtain ⟨w,hw⟩ := exists_offset_orientation s v hdir hinj hs hm
  let a : Fin 8 → ZMod 2 := fun x => w (e x)
  refine ⟨a,fun i => ?_⟩
  let b := F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a
  change b ∈ F.normalSpace F.blockKernel le_rfl
  have hb : L b = v i + delta (s i) w := by
    funext x
    change F.displacement (u i) (e.symm x) + w (e (F.blockPerm.rangeRestrict (u i) • e.symm x)) + w (e (e.symm x)) =
      F.displacement (u i) (e.symm x) + (w (s i ^^^ x) + w x)
    rw [he,Equiv.apply_symm_apply,add_assoc]
  have hbK : L b ∈ (F.normalSpace F.blockKernel le_rfl).map L.toLinearMap :=
    (hK (L b)).mpr (hb.symm ▸ hw i)
  obtain ⟨y,hy,hyb⟩ := Submodule.mem_map.mp hbK
  exact L.injective hyb ▸ hy

/-- info: 'Erdos1162.CyclicBlockCoordinates.exists_source_orientation_of_regular_eight_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_source_orientation_of_regular_eight_carries

end Erdos1162.CyclicBlockCoordinates
