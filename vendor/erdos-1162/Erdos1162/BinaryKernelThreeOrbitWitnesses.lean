module

public import Erdos1162.BinaryKernelAugmentation
public import Erdos1162.BinaryIndexTwoAmbientRank
import Mathlib.Tactic

/-!
# Kernel containment from three orbit witnesses

For pair coordinates of `U` with block kernel `K` and a normal subgroup `N` whose top image has
index two and with `[K, N]` inside the relative denominator of `N ⊓ K`, suppose every vector outside
the flip space of `N ⊓ K` has three translates with pairwise sums outside its augmentation. Then
`K ≤ N` and `N` has index two (`kernel_le_and_index_two_of_three_orbit_witnesses`).
-/

public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I)

omit [Finite X] [Finite I] in
private theorem shifts_comp (g h : F.blockPerm.range) (v : I → ZMod 2) :
    shift g (shift h v) = shift (g*h) v := by
  funext i
  simp only [shift_apply,mul_inv_rev,mul_smul]

omit [Finite X] in
/-- Three separated translates modulo the actual augmentation rule out a
kernel vector outside the normal intersection when the actual image has index two. -/
theorem kernel_le_and_index_two_of_three_orbit_witnesses
    (N : Subgroup U) [N.Normal] (hIndex : (N.map F.blockPerm.rangeRestrict).index = 2)
    (hComm : ⁅F.blockKernel,N⁆ ≤ relativeBurnsideDenominator (N ⊓ F.blockKernel))
    (hWitness : ∀ v : I → ZMod 2, v ∉ F.normalSpace (N ⊓ F.blockKernel) inf_le_right →
      ∃ g : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (g i) v + shift (g j) v ∉ binaryAugmentation F.blockPerm.range
          (F.normalSpace (N ⊓ F.blockKernel) inf_le_right)) : F.blockKernel ≤ N ∧ N.index = 2 := by
  let K := F.blockKernel
  let B := N ⊓ K
  let hBK : B ≤ K := inf_le_right
  let D := relativeBurnsideDenominator B
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects B)).Normal
  let hDK : D ≤ K := (relativeBurnsideDenominator_le B).trans hBK
  let P := N.map F.blockPerm.rangeRestrict
  let : P.Normal := Subgroup.Normal.map inferInstance _ F.blockPerm.rangeRestrict_surjective
  let R := F.normalSpace D hDK
  have hR : R = binaryAugmentation F.blockPerm.range (F.normalSpace B hBK) :=
    F.normalSpace_relativeDenominator_eq_augmentation B hBK
  have hn : ⁅N,K⁆ ≤ D := by rw [Subgroup.commutator_comm]; exact hComm
  have hKernel : K ≤ N := by
    intro k hk
    let v := F.displacement (⟨k,hk⟩ : K)
    by_contra! hN
    have hv : v ∉ F.normalSpace B hBK := by
      intro hv
      change ∃ b : B, F.displacement (⟨b.val,hBK b.property⟩ : F.blockKernel) = v at hv
      obtain ⟨b,hb⟩ := hv
      have hbk : (⟨b.val,hBK b.property⟩ : K) = ⟨k,hk⟩ :=
        F.displacementVector_injective (congrArg Multiplicative.ofAdd hb)
      have hbk' : b.val = k := congrArg (fun w : K => w.val) hbk
      exact hN (hbk' ▸ b.property.1)
    have hFixed (t : F.blockPerm.range) (ht : t ∈ P) : shift t v + v ∈ R := by
      obtain ⟨u,hu,rfl⟩ := ht
      have hd : ⁅u,k⁆ ∈ D := hn (Subgroup.commutator_mem_commutator hu hk)
      let d : D := ⟨⁅u,k⁆,hd⟩
      let a : K := ⟨k,hk⟩
      have he : (⟨d.val,hDK d.property⟩ : K) = MulAut.conjNormal u a * a⁻¹ := Subtype.ext rfl
      have hm : F.displacement (⟨d.val,hDK d.property⟩ : K) ∈ R := ⟨d,rfl⟩
      rw [he,F.bits_commutator_eq_top_difference] at hm
      exact hm
    obtain ⟨g,hg⟩ := hWitness v hv
    let q : Fin 3 → F.blockPerm.range ⧸ P := fun j => QuotientGroup.mk' P (g j)
    have hi : Function.Injective q := by
      intro i j hij
      by_contra! hij'
      have hmem : (g i)⁻¹ * g j ∈ P := QuotientGroup.eq.mp hij
      have hm := F.normalSpace_stable D hDK (g i) _ (hFixed _ hmem)
      change shift (g i) (shift ((g i)⁻¹ * g j) v + v) ∈ R at hm
      rw [map_add,F.shifts_comp,mul_inv_cancel_left,add_comm,hR] at hm
      exact hg i j hij' hm
    have hn := Nat.card_le_card_of_injective q hi
    change Nat.card (Fin 3) ≤ P.index at hn
    rw [Nat.card_fin,show P.index = 2 from hIndex] at hn
    omega
  have hI : N.index = 2 := by
    rw [← N.index_map_eq F.blockPerm.rangeRestrict_surjective]
    · exact hIndex
    · simpa only [MonoidHom.ker_rangeRestrict] using hKernel
  exact ⟨hKernel,hI⟩

/-- info: 'Erdos1162.CyclicBlockCoordinates.kernel_le_and_index_two_of_three_orbit_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_le_and_index_two_of_three_orbit_witnesses

end Erdos1162.CyclicBlockCoordinates
